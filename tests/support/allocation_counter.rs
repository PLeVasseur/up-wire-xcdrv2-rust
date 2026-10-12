/********************************************************************************
 * Copyright (c) 2026 Contributors to the Eclipse Foundation
 *
 * See the NOTICE file(s) distributed with this work for additional
 * information regarding copyright ownership.
 *
 * This program and the accompanying materials are made available under the
 * terms of the Apache License Version 2.0 which is available at
 * https://www.apache.org/licenses/LICENSE-2.0
 *
 * SPDX-License-Identifier: Apache-2.0
 ********************************************************************************/

//! Synchronous allocation observations; no production allocator change.
use std::{alloc::System, cell::Cell, sync::Once};
use tracking_allocator::{
    AllocationGroupId, AllocationGroupToken, AllocationRegistry, AllocationTracker, Allocator,
};

#[global_allocator]
static ALLOCATOR: Allocator<System> = Allocator::system();
static INIT: Once = Once::new();

#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub bytes_total: u64,
    pub bytes_max: u64,
    pub bytes_largest: u64,
    pub count_total: u64,
    live: u64,
    invalid_accounting: bool,
}

thread_local! {
    static ACTIVE: Cell<Option<(usize, Stats)>> = const { Cell::new(None) };
}

struct Observer;
impl AllocationTracker for Observer {
    fn allocated(&self, _: usize, size: usize, _: usize, group: AllocationGroupId) {
        let _ = ACTIVE.try_with(|active| {
            if let Some((wanted, mut stats)) = active.get() {
                if group.as_usize().get() == wanted {
                    let size = size as u64;
                    stats.bytes_total = stats.bytes_total.saturating_add(size);
                    stats.live = stats.live.saturating_add(size);
                    stats.bytes_max = stats.bytes_max.max(stats.live);
                    stats.bytes_largest = stats.bytes_largest.max(size);
                    stats.count_total = stats.count_total.saturating_add(1);
                    active.set(Some((wanted, stats)));
                }
            }
        });
    }

    fn deallocated(
        &self,
        _: usize,
        size: usize,
        _: usize,
        source: AllocationGroupId,
        _: AllocationGroupId,
    ) {
        let _ = ACTIVE.try_with(|active| {
            if let Some((wanted, mut stats)) = active.get() {
                if source.as_usize().get() == wanted {
                    match stats.live.checked_sub(size as u64) {
                        Some(live) => stats.live = live,
                        None => stats.invalid_accounting = true,
                    }
                    active.set(Some((wanted, stats)));
                }
            }
        });
    }
}

struct Reset;
impl Drop for Reset {
    fn drop(&mut self) {
        ACTIVE.with(|active| active.set(None));
    }
}

pub fn measure(f: impl FnOnce()) -> Stats {
    INIT.call_once(|| {
        AllocationRegistry::set_global_tracker(Observer).unwrap();
        AllocationRegistry::enable_tracking();
    });
    let mut token = AllocationGroupToken::register().unwrap();
    let id = token.id().as_usize().get();
    let _group = token.enter();
    ACTIVE.with(|active| {
        assert!(active.get().is_none(), "nested measurement is unsupported");
        active.set(Some((id, Stats::default())));
    });
    let reset = Reset;
    f();
    let stats = ACTIVE.with(|active| active.take().unwrap().1);
    drop(reset);
    assert!(
        !stats.invalid_accounting,
        "allocation group accounting mismatch"
    );
    eprintln!(
        "allocation count={} total={} largest={} peak={}",
        stats.count_total, stats.bytes_total, stats.bytes_largest, stats.bytes_max
    );
    stats
}

#[test]
fn observer_distinguishes_total_largest_peak_and_preexisting_storage() {
    let old = vec![0u8; 128];
    let stats = measure(|| {
        drop(old);
        let first = std::hint::black_box(vec![0u8; 16]);
        let second = std::hint::black_box(vec![0u8; 64]);
        drop(first);
        drop(second);
        drop(std::hint::black_box(vec![0u8; 32]));
    });
    assert_eq!(
        (
            stats.count_total,
            stats.bytes_total,
            stats.bytes_largest,
            stats.bytes_max,
            stats.live
        ),
        (3, 112, 64, 80, 0)
    );
}

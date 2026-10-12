#!/usr/bin/env python3
# Copyright (c) 2026 Contributors to the Eclipse Foundation
# SPDX-License-Identifier: Apache-2.0
"""Check the Eclipse license block on tracked Rust sources and test fixtures."""
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[2]
paths = [Path(name) for name in subprocess.check_output(
    ['git', 'ls-files', '--cached', '--others', '--exclude-standard'], cwd=root, text=True
).splitlines() if name.endswith('.rs')]
required = ['Copyright (c)', 'Contributors to the Eclipse Foundation',
            'See the NOTICE file(s)', 'terms of the Apache License Version 2.0',
            'https://www.apache.org/licenses/LICENSE-2.0', 'SPDX-License-Identifier: Apache-2.0']
bad = [str(path) for path in paths if not (root / path).read_text().startswith('/********************************************************************************\n')
       or any(part not in (root / path).read_text().split('*/', 1)[0] for part in required)]
if not paths or bad:
    raise SystemExit('Missing Eclipse Rust header: ' + ', '.join(bad))
print(f'PASS Eclipse headers: {len(paths)} Rust files')

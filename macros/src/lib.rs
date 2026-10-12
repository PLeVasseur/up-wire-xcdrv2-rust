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

//! Derive support for fixed-field XCDRv2 payload mappings.

use proc_macro::TokenStream;
use quote::quote;
use syn::{parse_macro_input, Data, DeriveInput, Fields, LitStr};

/// Derives a fixed-size little-endian XCDRv2 mapping for a named or unit struct.
///
/// Fields must implement the sealed fixed-field contract from `up-wire-xcdrv2`.
#[proc_macro_derive(XcdrV2Type, attributes(xcdr_v2, xcdrv2))]
pub fn derive_xcdr_v2_type(input: TokenStream) -> TokenStream {
    expand_xcdr_v2_type(parse_macro_input!(input as DeriveInput))
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

fn expand_xcdr_v2_type(input: DeriveInput) -> syn::Result<proc_macro2::TokenStream> {
    let name = &input.ident;
    let type_name = type_name(&input)?;
    let fields = match &input.data {
        Data::Struct(data) => match &data.fields {
            Fields::Named(fields) => fields
                .named
                .iter()
                .map(|field| {
                    Ok((
                        field
                            .ident
                            .as_ref()
                            .expect("named fields have identifiers")
                            .clone(),
                        field.ty.clone(),
                    ))
                })
                .collect::<syn::Result<Vec<_>>>()?,
            Fields::Unit => Vec::new(),
            other => {
                return Err(syn::Error::new_spanned(
                    other,
                    "XcdrV2Type derive supports named-field structs and unit structs only",
                ));
            }
        },
        _ => {
            return Err(syn::Error::new_spanned(
                &input.ident,
                "XcdrV2Type derive supports structs only",
            ));
        }
    };

    let field_idents = fields.iter().map(|(ident, _)| ident).collect::<Vec<_>>();
    let field_tys = fields.iter().map(|(_, ty)| ty).collect::<Vec<_>>();
    let encoded_len = field_tys.iter().fold(
        quote!(::up_wire_xcdrv2::XCDR_V2_ENCAPSULATION_LEN),
        |offset, ty| {
            quote!(::up_wire_xcdrv2::xcdr_v2_field_end(
                #offset,
                <#ty as ::up_wire_xcdrv2::XcdrV2Field>::ALIGNMENT,
                <#ty as ::up_wire_xcdrv2::XcdrV2Field>::ENCODED_LEN,
            ))
        },
    );
    let mut generics = input.generics.clone();
    {
        let where_clause = generics.make_where_clause();
        for ty in &field_tys {
            where_clause
                .predicates
                .push(syn::parse_quote!(#ty: ::up_wire_xcdrv2::XcdrV2Field));
        }
    }
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    Ok(quote! {
        impl #impl_generics ::up_wire_xcdrv2::XcdrV2Mappable
            for #name #ty_generics #where_clause
        {
            const TYPE_NAME: &'static str = #type_name;
            const ENCODED_LEN: usize = #encoded_len;

            fn encode_xcdr_v2(
                &self,
                dst: &mut [u8],
            ) -> Result<(), ::up_rust::UWireError> {
                let encoded_len =
                    <Self as ::up_wire_xcdrv2::XcdrV2Mappable>::ENCODED_LEN;
                let mut encoder = ::up_wire_xcdrv2::XcdrV2Encoder::new(dst, encoded_len)?;
                encoder.write_encapsulation()?;
                #(
                    ::up_wire_xcdrv2::XcdrV2Field::encode_field(
                        &self.#field_idents,
                        &mut encoder,
                    )?;
                )*
                encoder.finish()
            }

            fn decode_xcdr_v2(src: &[u8]) -> Result<Self, ::up_rust::UWireError> {
                let encoded_len =
                    <Self as ::up_wire_xcdrv2::XcdrV2Mappable>::ENCODED_LEN;
                let mut decoder = ::up_wire_xcdrv2::XcdrV2Decoder::new(src, encoded_len)?;
                decoder.read_encapsulation()?;
                let value = Self {
                    #(
                        #field_idents: <#field_tys as ::up_wire_xcdrv2::XcdrV2Field>::decode_field(
                            &mut decoder,
                        )?,
                    )*
                };
                decoder.finish()?;
                Ok(value)
            }
        }
    })
}

fn type_name(input: &DeriveInput) -> syn::Result<String> {
    for attr in &input.attrs {
        if attr.path().is_ident("xcdr_v2") || attr.path().is_ident("xcdrv2") {
            let mut configured = None;
            attr.parse_nested_meta(|meta| {
                if meta.path.is_ident("type_name") {
                    let value: LitStr = meta.value()?.parse()?;
                    configured = Some(value.value());
                    Ok(())
                } else {
                    Err(meta.error("unsupported XcdrV2Type attribute"))
                }
            })?;
            if let Some(configured) = configured {
                return Ok(configured);
            }
        }
    }

    Ok(input.ident.to_string())
}

// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

#![no_main]

#[path = "../../examples/support/fuzz_target.rs"]
pub mod fuzz_target;

libfuzzer_sys::fuzz_target!(|input: &[u8]| {
    fuzz_target::p0_state_roundtrip(input);
});

// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

#[path = "support/fuzz_target.rs"]
mod fuzz_target;

use std::fs;
use std::path::PathBuf;

fn main() {
    let mut args = std::env::args_os().skip(1);
    let mode = args
        .next()
        .expect("usage: fuzz_corpus_replay <scripted_graph|serialized_graph|write-seed> <path>");
    let path = PathBuf::from(args.next().expect("corpus path is required"));
    let mode = mode.to_string_lossy();
    if mode == "write-seed" {
        fuzz_target::write_serialized_seed(&path).expect("write serialized corpus seed");
        return;
    }
    let entries = fs::read_dir(&path).expect("read corpus directory");
    let mut files = entries
        .map(|entry| entry.expect("read corpus entry").path())
        .filter(|entry| entry.is_file())
        .collect::<Vec<_>>();
    files.sort();
    for entry in &files {
        let bytes = fs::read(entry).expect("read corpus input");
        match mode.as_ref() {
            "scripted_graph" => fuzz_target::scripted_graph(&bytes),
            "serialized_graph" => fuzz_target::serialized_graph(&bytes),
            _ => panic!("unknown corpus mode: {mode}"),
        }
    }
    println!("replayed {} {} corpus entries", files.len(), mode);
}

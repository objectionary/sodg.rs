// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

#[path = "support/fuzz_target.rs"]
mod fuzz_target;

use std::fs;
use std::path::{Path, PathBuf};
use std::str::FromStr as _;

use sodg::{Hex, Label, Sodg};

fn main() {
    let mut args = std::env::args_os().skip(1);
    let mode = args
        .next()
        .expect(
            "usage: fuzz_corpus_replay <target|write-seed> <path>; targets are scripted_graph, serialized_graph, p0_state_roundtrip, p1_slice_lookup, and p2_render_exports",
        );
    let path = PathBuf::from(args.next().expect("corpus path is required"));
    let mode = mode.to_string_lossy();
    if mode == "write-seed" {
        write_serialized_seed(&path).expect("write serialized corpus seed");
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
            "p0_state_roundtrip" => fuzz_target::p0_state_roundtrip(&bytes),
            "p1_slice_lookup" => fuzz_target::p1_slice_lookup(&bytes),
            "p2_render_exports" => fuzz_target::p2_render_exports(&bytes),
            _ => panic!("unknown corpus mode: {mode}"),
        }
    }
    println!("replayed {} {} corpus entries", files.len(), mode);
}

/// Generate a valid serialized-graph corpus entry from the same API chain.
fn write_serialized_seed(path: &Path) -> std::io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let mut graph: Sodg<16> = Sodg::empty(256);
    let child_label = Label::from_str("child<&").expect("valid label");
    let root = graph.formation(&[child_label]);
    let child = graph.formation(&[]);
    graph.put(root, child_label, child);
    graph.delta(child, &Hex::from_str_bytes("seed-data"));
    graph.lambda(child, "L_<&payload");
    graph.save(path).map(|_| ()).map_err(std::io::Error::other)
}

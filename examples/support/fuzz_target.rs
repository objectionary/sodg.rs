// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use sodg::{Hex, Script, Sodg};

const MAX_INPUT: usize = 8 * 1024;
const MAX_LINES: usize = 128;
const GRAPH_CAPACITY: usize = 256;
static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);

/// Exercise the public text parser and the graph operations it deploys.
pub fn scripted_graph(input: &[u8]) {
    if input.len() > MAX_INPUT {
        return;
    }
    let text = String::from_utf8_lossy(input);
    if text.lines().take(MAX_LINES + 1).count() > MAX_LINES {
        return;
    }
    let mut graph: Sodg<16> = Sodg::empty(GRAPH_CAPACITY);
    if Script::from_str(text.as_ref())
        .deploy_to(&mut graph)
        .is_err()
    {
        return;
    }
    exercise_graph(&graph, input);
    save_and_reload(&graph, input);
}

/// Exercise the public file loader with arbitrary serialized graph bytes.
pub fn serialized_graph(input: &[u8]) {
    if input.len() > MAX_INPUT {
        return;
    }
    let _ = with_temp_file(input, |path| {
        if let Ok(graph) = Sodg::<16>::load(path) {
            exercise_graph(&graph, input);
        }
    });
}

fn exercise_graph(graph: &Sodg<16>, input: &[u8]) {
    let keys = graph.keys();
    if keys.len() > GRAPH_CAPACITY {
        return;
    }
    let _ = graph.is_empty();
    let _ = graph.len();
    let _ = format!("{graph:?}");
    let _ = format!("{graph}");
    let _ = graph.to_dot();
    let _ = graph.to_xml();

    for cell in &keys {
        let _ = graph.kind(*cell);
        let _ = graph.attrs(*cell);
        let _ = graph.atom(*cell);
        let _ = graph.c_print(*cell);
        for (attr, _) in graph.kids(*cell) {
            let _ = graph.kid(*cell, *attr);
            let _ = graph.find_with_closure(*cell, &attr.to_string(), |_, _| Ok(String::new()));
        }
        if let Some(data) = graph.data(*cell) {
            let _ = data.bytes();
            let _ = data.len();
            let _ = data.is_empty();
            let _ = data.print();
            let _ = data.to_vec();
            let _ = data.to_bool();
            let _ = data.to_i64();
            let _ = data.to_f64();
            let _ = data.to_utf8();
            let skip =
                input.first().copied().unwrap_or_default() as usize % data.len().saturating_add(1);
            let _ = data.tail(skip);
            let _ = data.concat(&Hex::from_slice(input));
        }
    }

    if !keys.is_empty() {
        let root = if keys.contains(&0) { 0 } else { keys[0] };
        let _ = graph.inspect(root);
        let _ = graph.slice(root);
        let _ = graph.slice_some(root, |_, _, _| true);
        let _ = graph.slice_some(root, |_, _, _| false);
        let _ = graph.find_with_closure(root, "", |_, _| Ok(String::new()));
        let _ = graph.find_with_closure(root, "missing", |_, _| Ok(String::new()));
        let _ = graph.find_with_closure(root, "νnot-a-number", |_, _| Ok(String::new()));
        let _ = graph.find_with_closure(root, "ν999999", |_, _| Ok(String::new()));

        if is_rooted_tree(graph, root) {
            let _ = merge_tree(graph, root);
        }
    }
}

fn merge_tree(graph: &Sodg<16>, root: usize) -> Option<Sodg<16>> {
    let mut destination: Sodg<16> = Sodg::empty(GRAPH_CAPACITY);
    let target = destination.formation(&[]);
    destination.merge(graph, target, root).ok()?;
    Some(destination)
}

fn is_rooted_tree(graph: &Sodg<16>, root: usize) -> bool {
    fn visit(graph: &Sodg<16>, cell: usize, seen: &mut Vec<usize>) -> bool {
        if seen.contains(&cell) {
            return false;
        }
        seen.push(cell);
        graph.kids(cell).all(|(_, kid)| visit(graph, *kid, seen))
    }

    let mut seen = Vec::new();
    visit(graph, root, &mut seen) && seen.len() == graph.len()
}

fn save_and_reload(graph: &Sodg<16>, input: &[u8]) {
    let path = temp_path();
    if OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .is_err()
    {
        return;
    }
    if graph.save(&path).is_ok()
        && let Ok(loaded) = Sodg::<16>::load(&path)
    {
        exercise_graph(&loaded, input);
    }
    let _ = fs::remove_file(path);
}

fn with_temp_file<R>(input: &[u8], action: impl FnOnce(&std::path::Path) -> R) -> Option<R> {
    let path = temp_path();
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .ok()?;
    if file.write_all(input).is_err() {
        let _ = fs::remove_file(path);
        return None;
    }
    drop(file);
    let result = action(&path);
    let _ = fs::remove_file(path);
    Some(result)
}

fn temp_path() -> PathBuf {
    let id = NEXT_FILE.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("sodg-fuzz-{}-{id}.bin", std::process::id()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn merges_tree_with_nonzero_root() {
        let mut graph: Sodg<16> = Sodg::empty(GRAPH_CAPACITY);
        graph.formation(&[]);
        let root = graph.formation(&[]);
        graph.delta(root, &Hex::from(42_i64));
        let graph = graph.slice(root).expect("slice at nonzero root");
        assert!(is_rooted_tree(&graph, root));

        let merged = merge_tree(&graph, root).expect("merge nonzero root into a fresh graph");
        assert_eq!(1, merged.len());
        assert_eq!(Some(Hex::from(42_i64)), merged.data(0));
    }
}

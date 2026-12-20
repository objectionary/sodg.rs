// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

use std::collections::BTreeSet;
use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use sodg::{Hex, Kind, Label, Script, Sodg};
use sxd_xpath::evaluate_xpath;

const MAX_INPUT: usize = 8 * 1024;
const MAX_LINES: usize = 128;
const GRAPH_CAPACITY: usize = 256;
static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);

/// Exercise the public text parser and the graph operations it deploys.
pub fn scripted_graph(input: &[u8]) {
    let Some(graph) = graph_from_script(input) else {
        return;
    };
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

/// Verify graph state, merge behavior, and cell-ID reuse across public APIs.
pub fn p0_state_roundtrip(input: &[u8]) {
    let Some(graph) = graph_from_script(input) else {
        return;
    };

    let original = snapshot(&graph);
    if let Some(loaded) = save_and_load(&graph) {
        assert_eq!(original, snapshot(&loaded));
    } else {
        return;
    }

    assert_clone_shrink_reuse(&graph, &original);
    assert_tree_merges(&graph);
}

/// Verify slicing and both direct and resolver-based graph lookups.
pub fn p1_slice_lookup(input: &[u8]) {
    let Some(graph) = graph_from_script(input) else {
        return;
    };
    let keys = graph.keys();
    for root in &keys {
        let included = reachable_cells(&graph, *root, |_, _, _| true);
        let sliced = graph.slice(*root).expect("slice of a live cell");
        assert_slice_matches(&graph, &sliced, &included);

        let included = reachable_cells(&graph, *root, |from, to, label| {
            edge_selected(input, from, to, label)
        });
        let partial = graph
            .slice_some(*root, |from, to, label| {
                edge_selected(input, from, to, label)
            })
            .expect("partial slice of a live cell");
        assert_slice_matches(&graph, &partial, &included);
    }

    assert_direct_lookups(&graph);
    assert_resolver_lookup(&graph, input);
}

/// Verify XML and DOT output against a valid graph loaded from disk.
pub fn p2_render_exports(input: &[u8]) {
    let Some(graph) = graph_from_script(input) else {
        return;
    };
    let Some(loaded) = save_and_load(&graph) else {
        return;
    };
    if loaded.len() <= GRAPH_CAPACITY {
        exercise_graph(&loaded, input);
        assert_rendered_exports(&loaded);
    }
}

fn graph_from_script(input: &[u8]) -> Option<Sodg<16>> {
    if input.len() > MAX_INPUT {
        return None;
    }
    let text = String::from_utf8_lossy(input);
    if text.lines().take(MAX_LINES + 1).count() > MAX_LINES {
        return None;
    }
    let mut graph: Sodg<16> = Sodg::empty(GRAPH_CAPACITY);
    Script::from_str(text.as_ref()).deploy_to(&mut graph).ok()?;
    Some(graph)
}

#[derive(Debug, PartialEq, Eq)]
struct GraphSnapshot {
    cells: Vec<CellSnapshot>,
    next_id: usize,
}

#[derive(Debug, PartialEq, Eq)]
struct CellSnapshot {
    id: usize,
    kind: Kind,
    attrs: Vec<Label>,
    edges: Vec<(Label, usize)>,
    data: Option<Vec<u8>>,
    atom: Option<String>,
}

fn snapshot(graph: &Sodg<16>) -> GraphSnapshot {
    let cells = graph
        .keys()
        .into_iter()
        .map(|id| {
            let mut edges = graph
                .kids(id)
                .map(|(label, target)| (*label, *target))
                .collect::<Vec<_>>();
            edges.sort_unstable_by_key(|(label, _)| *label);
            CellSnapshot {
                id,
                kind: graph.kind(id),
                attrs: graph.attrs(id).to_vec(),
                edges,
                data: graph.data(id).map(|value| value.bytes().to_vec()),
                atom: graph.atom(id).map(str::to_owned),
            }
        })
        .collect();
    let next_id = graph.clone().formation(&[]);
    GraphSnapshot { cells, next_id }
}

fn save_and_load(graph: &Sodg<16>) -> Option<Sodg<16>> {
    let path = temp_path();
    if OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .is_err()
    {
        return None;
    }
    graph.save(&path).expect("save a valid in-memory graph");
    let result = Some(Sodg::<16>::load(&path).expect("reload a valid in-memory graph"));
    let _ = fs::remove_file(path);
    result
}

fn assert_clone_shrink_reuse(graph: &Sodg<16>, original: &GraphSnapshot) {
    let mut clone = graph.clone();
    clone.shrink(0);
    assert!(clone.is_empty());
    assert_eq!(*original, snapshot(graph));

    let root_label = Label::Alpha(17);
    let root = clone.formation(&[root_label]);
    clone.delta(root, &Hex::from(42_i64));
    clone.lambda(root, "L_reused");
    let child = clone.formation(&[]);
    clone.put(root, root_label, child);
    clone.shrink(root);
    assert!(clone.is_empty());

    let reused = clone.formation(&[Label::Alpha(18)]);
    assert_eq!(root, reused);
    assert_eq!(Kind::Formation, clone.kind(reused));
    assert_eq!(&[Label::Alpha(18)], clone.attrs(reused));
    assert_eq!(None, clone.data(reused));
    assert_eq!(None, clone.atom(reused));
    assert_eq!(0, clone.kids(reused).count());

    let before_reload = snapshot(&clone);
    let loaded = save_and_load(&clone).expect("save and reload a reused cell ID");
    assert_eq!(before_reload, snapshot(&loaded));
    assert_eq!(*original, snapshot(graph));
}

fn assert_tree_merges(graph: &Sodg<16>) {
    for root in graph.keys() {
        let Ok(tree) = graph.slice(root) else {
            continue;
        };
        if !is_rooted_tree(&tree, root) {
            continue;
        }

        let mut destination: Sodg<16> = Sodg::empty(GRAPH_CAPACITY);
        let target = destination.formation(&[]);
        destination
            .merge(&tree, target, root)
            .expect("merge a tree into a fresh root");
        assert_tree_equivalent(&tree, root, &destination, target);

        let after_first_merge = snapshot(&destination);
        destination
            .merge(&tree, target, root)
            .expect("merge the same tree twice");
        assert_eq!(after_first_merge, snapshot(&destination));
    }
}

fn assert_tree_equivalent(left: &Sodg<16>, left_root: usize, right: &Sodg<16>, right_root: usize) {
    assert_eq!(left.kind(left_root), right.kind(right_root));
    assert_eq!(left.attrs(left_root), right.attrs(right_root));
    assert_eq!(
        left.data(left_root).map(|value| value.bytes().to_vec()),
        right.data(right_root).map(|value| value.bytes().to_vec())
    );
    assert_eq!(left.atom(left_root), right.atom(right_root));

    let mut left_edges = left
        .kids(left_root)
        .map(|(label, target)| (*label, *target))
        .collect::<Vec<_>>();
    let mut right_edges = right
        .kids(right_root)
        .map(|(label, target)| (*label, *target))
        .collect::<Vec<_>>();
    left_edges.sort_unstable_by_key(|(label, _)| *label);
    right_edges.sort_unstable_by_key(|(label, _)| *label);
    assert_eq!(
        left_edges
            .iter()
            .map(|(label, _)| label)
            .collect::<Vec<_>>(),
        right_edges
            .iter()
            .map(|(label, _)| label)
            .collect::<Vec<_>>()
    );
    for ((_, left_child), (_, right_child)) in left_edges.iter().zip(right_edges) {
        assert_tree_equivalent(left, *left_child, right, right_child);
    }
}

fn reachable_cells(
    graph: &Sodg<16>,
    root: usize,
    mut include: impl FnMut(usize, usize, Label) -> bool,
) -> BTreeSet<usize> {
    let mut included = BTreeSet::from([root]);
    let mut pending = vec![root];
    while let Some(cell) = pending.pop() {
        for (label, target) in graph.kids(cell) {
            if !included.contains(target) && include(cell, *target, *label) {
                included.insert(*target);
                pending.push(*target);
            }
        }
    }
    included
}

fn edge_selected(input: &[u8], from: usize, to: usize, label: Label) -> bool {
    let selector = if input.is_empty() {
        0
    } else {
        input[(from + to) % input.len()]
    };
    let label_hash = label.to_string().bytes().fold(0_u8, u8::wrapping_add);
    selector.wrapping_add(label_hash) & 1 == 0
}

fn assert_slice_matches(source: &Sodg<16>, slice: &Sodg<16>, included: &BTreeSet<usize>) {
    assert_eq!(included.iter().copied().collect::<Vec<_>>(), slice.keys());
    for id in included {
        assert_eq!(source.kind(*id), slice.kind(*id));
        assert_eq!(source.attrs(*id), slice.attrs(*id));
        assert_eq!(source.data(*id), slice.data(*id));
        assert_eq!(source.atom(*id), slice.atom(*id));

        let mut expected = source
            .kids(*id)
            .filter(|(_, target)| included.contains(target))
            .map(|(label, target)| (*label, *target))
            .collect::<Vec<_>>();
        let mut actual = slice
            .kids(*id)
            .map(|(label, target)| (*label, *target))
            .collect::<Vec<_>>();
        expected.sort_unstable_by_key(|(label, _)| *label);
        actual.sort_unstable_by_key(|(label, _)| *label);
        assert_eq!(expected, actual);
    }
}

fn assert_direct_lookups(graph: &Sodg<16>) {
    for cell in graph.keys() {
        for (label, target) in graph.kids(cell) {
            let locator = label.to_string();
            if locator.contains('.') || locator.starts_with('ν') {
                continue;
            }
            assert_eq!(
                *target,
                graph
                    .find_with_closure(cell, &locator, |_, _| Ok(String::new()))
                    .expect("resolve a present edge label")
            );
        }
    }
}

fn assert_resolver_lookup(graph: &Sodg<16>, input: &[u8]) {
    let keys = graph.keys();
    let Some(&root) = keys.first() else {
        return;
    };
    let Some(missing) = unused_label(graph, root) else {
        return;
    };
    let target = keys[input.first().copied().unwrap_or_default() as usize % keys.len()];
    let mut resolver_called = false;
    let found = graph
        .find_with_closure(root, &missing.to_string(), |_, _| {
            resolver_called = true;
            Ok(format!("ν{target}"))
        })
        .expect("resolve a missing edge through the absolute-cell resolver");
    assert!(resolver_called);
    assert_eq!(target, found);
}

fn unused_label(graph: &Sodg<16>, cell: usize) -> Option<Label> {
    (0xE000..=0xF8FF)
        .filter_map(char::from_u32)
        .map(Label::Greek)
        .find(|label| graph.kid(cell, *label).is_none())
}

fn assert_rendered_exports(graph: &Sodg<16>) {
    let dot = graph.to_dot();
    for cell in graph.keys() {
        assert!(
            dot.contains(&format!("  c{cell}[shape=circle,label=\"c{cell}\"")),
            "DOT output omitted c{cell}"
        );
        let mut edges = graph
            .kids(cell)
            .map(|(label, target)| (*label, *target))
            .collect::<Vec<_>>();
        edges.sort_unstable_by_key(|(label, _)| *label);
        for (label, target) in edges {
            let escaped = label
                .to_string()
                .replace('\\', "\\\\")
                .replace('"', "\\\"")
                .replace('\n', "\\n")
                .replace('\r', "\\r");
            assert!(
                dot.contains(&format!("  c{cell} -> c{target} [label=\"{escaped}\"")),
                "DOT output omitted edge c{cell}.{label} -> c{target}"
            );
        }
    }

    let Ok(xml) = graph.to_xml() else {
        return;
    };
    let package = sxd_document::parser::parse(&xml).expect("XML output must be well formed");
    let document = package.as_document();
    assert_eq!(graph.len(), xpath_count(&document, "count(/sodg/cell)"));
    for cell in graph.keys() {
        let base = format!("/sodg/cell[@id='{cell}']");
        assert_eq!(
            cell.to_string(),
            xpath_string(&document, &format!("{base}/@id"))
        );
        let (kind, attr) = match graph.kind(cell) {
            Kind::Void => (None, None),
            Kind::Formation => (Some("formation"), None),
            Kind::Dispatch(attr) => (Some("dispatch"), Some(attr.to_string())),
            Kind::Application(attr) => (Some("application"), Some(attr.to_string())),
            Kind::Termination => (Some("termination"), None),
        };
        assert_xml_optional_text(&document, &format!("{base}/@kind"), kind);
        assert_xml_optional_text(&document, &format!("{base}/@attr"), attr.as_deref());
        let data = graph.data(cell);
        if let Some(value) = data {
            assert_eq!(1, xpath_count(&document, &format!("count({base}/data)")));
            assert_eq!(
                value.print().replace('-', " "),
                xpath_string(&document, &format!("{base}/data"))
            );
        } else {
            assert_eq!(0, xpath_count(&document, &format!("count({base}/data)")));
        }
        assert_xml_optional_text(&document, &format!("{base}/lambda"), graph.atom(cell));

        let mut edges = graph
            .kids(cell)
            .map(|(label, target)| (*label, *target))
            .collect::<Vec<_>>();
        edges.sort_unstable_by_key(|(label, _)| *label);
        assert_eq!(
            edges.len(),
            xpath_count(&document, &format!("count({base}/e)"))
        );
        for (position, (label, target)) in edges.iter().enumerate() {
            let edge = format!("{base}/e[{}]", position + 1);
            assert_eq!(
                label.to_string(),
                xpath_string(&document, &format!("{edge}/@a"))
            );
            assert_eq!(
                target.to_string(),
                xpath_string(&document, &format!("{edge}/@to"))
            );
        }
    }
}

fn xpath_string(document: &sxd_document::dom::Document, expression: &str) -> String {
    evaluate_xpath(document, expression)
        .expect("valid XPath expression")
        .string()
}

fn xpath_count(document: &sxd_document::dom::Document, expression: &str) -> usize {
    xpath_string(document, expression)
        .parse::<usize>()
        .expect("XPath count result")
}

fn assert_xml_optional_text(
    document: &sxd_document::dom::Document,
    expression: &str,
    expected: Option<&str>,
) {
    match expected {
        Some(value) => {
            assert_eq!(1, xpath_count(document, &format!("count({expression})")));
            assert_eq!(value, xpath_string(document, expression));
        }
        None => assert_eq!(0, xpath_count(document, &format!("count({expression})"))),
    }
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

    #[test]
    fn checks_state_roundtrip_and_reused_ids() {
        let script = "F η0 root child\nF η1 child leaf\nF η2 payload\n\
                      Δ η2 2A-00-FF\nλ η2 L_payload\n\
                      P η1 leaf η2\nP η0 child η1\n";
        p0_state_roundtrip(script.as_bytes());
    }

    #[test]
    fn checks_shared_path_slicing_and_resolver_lookup() {
        let script = "F η0 root left right\nF η1 branch next\nF η2 leaf\n\
                      P η1 next η2\nP η0 left η1\nP η0 right η1\n";
        p1_slice_lookup(script.as_bytes());
    }

    #[test]
    fn checks_xml_and_dot_match_graph_state() {
        let mut graph: Sodg<16> = Sodg::empty(GRAPH_CAPACITY);
        let root = graph.formation(&[]);
        let child = graph.formation(&[]);
        graph.put(
            root,
            <Label as std::str::FromStr>::from_str("a\"&<b").unwrap(),
            child,
        );
        graph.delta(child, &Hex::from_str_bytes("payload"));
        graph.lambda(child, "L_<&payload");
        assert_rendered_exports(&graph);
    }
}

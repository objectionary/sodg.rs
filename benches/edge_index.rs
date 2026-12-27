// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

/// Benchmarks for edge lookups, writes and path traversal on `Sodg<16>`.
///
/// Every group measures a vertex of a given out-degree: 1, 8, 15 and 16.
/// The shipped capacity is 16, so 16 is the widest vertex the current
/// flat index holds; degrees beyond it will arrive together with a
/// hybrid index, and this suite should grow to 17, 32 and 64 then.
///
/// The graphs are built outside the timed closures, so every measurement
/// prices only the operation under test on a fixed workload.
///
/// `cargo bench --bench edge_index` runs this file only.
use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, criterion_group, criterion_main};

use sodg::{Label, Sodg};

/// Out-degrees measured by every group.
const DEGREES: [usize; 4] = [1, 8, 15, 16];

/// Number of hops made by the path-traversal benchmark.
const DEPTH: usize = 4;

/// Builds a chain of `DEPTH + 1` cells where every cell but the last one
/// has exactly `degree` edges pointing to the next cell, labelled
/// `α0, α1, ..., α(degree-1)`.
fn chain(degree: usize) -> Sodg<16> {
    let mut g: Sodg<16> = Sodg::empty(DEPTH * 2 + 2);
    for _ in 0..=DEPTH {
        g.formation(&[]);
    }
    for level in 0..DEPTH {
        for d in 0..degree {
            g.put(level, Label::Alpha(d), level + 1);
        }
    }
    g
}

/// Locates the last edge of a vertex, which is the worst hit for a scan.
fn bench_lookup_hit(c: &mut Criterion) {
    let mut group = c.benchmark_group("edge_lookup_hit");
    for &degree in &DEGREES {
        group.bench_with_input(
            BenchmarkId::from_parameter(degree),
            &degree,
            |b, &degree| {
                let g = chain(degree);
                let label = Label::Alpha(degree - 1);
                b.iter(|| black_box(g.kid(black_box(0), black_box(label))));
            },
        );
    }
    group.finish();
}

/// Looks for a label that is absent from the vertex, which forces a scan
/// of every stored edge.
fn bench_lookup_miss(c: &mut Criterion) {
    let mut group = c.benchmark_group("edge_lookup_miss");
    for &degree in &DEGREES {
        group.bench_with_input(
            BenchmarkId::from_parameter(degree),
            &degree,
            |b, &degree| {
                let g = chain(degree);
                let label = Label::Alpha(degree);
                b.iter(|| black_box(g.kid(black_box(0), black_box(label))));
            },
        );
    }
    group.finish();
}

/// Rewrites all edges of a vertex, keeping its degree fixed.
fn bench_edge_write(c: &mut Criterion) {
    let mut group = c.benchmark_group("edge_write");
    for &degree in &DEGREES {
        group.bench_with_input(
            BenchmarkId::from_parameter(degree),
            &degree,
            |b, &degree| {
                let mut g = chain(degree);
                b.iter(|| {
                    for d in 0..degree {
                        g.put(black_box(0), black_box(Label::Alpha(d)), black_box(1));
                    }
                });
            },
        );
    }
    group.finish();
}

/// Walks a dot-separated locator of `DEPTH` segments through vertices
/// of the given degree.
fn bench_path_traversal(c: &mut Criterion) {
    let mut group = c.benchmark_group("path_traversal");
    for &degree in &DEGREES {
        group.bench_with_input(
            BenchmarkId::from_parameter(degree),
            &degree,
            |b, &degree| {
                let g = chain(degree);
                b.iter(|| {
                    black_box(
                        g.find_with_closure(black_box(0), "α0.α0.α0.α0", |_, _| {
                            Ok(String::new())
                        })
                        .unwrap(),
                    )
                });
            },
        );
    }
    group.finish();
}

criterion_group!(
    name = benches;
    config = Criterion::default().sample_size(20);
    targets = bench_lookup_hit, bench_lookup_miss, bench_edge_write, bench_path_traversal,
);
criterion_main!(benches);

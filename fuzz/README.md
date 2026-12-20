# Fuzz targets

These `cargo-fuzz` targets follow public SODG execution paths:

- `scripted_graph` feeds arbitrary UTF-8-lossy input to `Script::from_str` and
  `Script::deploy_to`, then exercises graph lookup, slicing, inspection,
  serialization, and XML/DOT output.
- `serialized_graph` writes arbitrary bytes to a temporary file and calls
  `Sodg::load`; successfully loaded graphs go through the same read and render
  operations.
- `p0_state_roundtrip` checks that all public cell state survives `save` and
  `load`, then exercises cloned graphs, `shrink`, cell-ID reuse, and repeated
  tree merging.
- `p1_slice_lookup` compares full and predicate-selected slices against the
  source graph, and checks direct edge lookups and resolver-based absolute
  lookups.
- `p2_render_exports` builds a graph from fuzzed script input, saves and reloads
  it, then checks XML nodes, cell kinds, assets and edges against the graph. It
  also checks DOT nodes and edges.

The shared target body lives in `examples/support/fuzz_target.rs`. The
`fuzz_corpus_replay` example calls the same functions, so the corpus coverage
measurement replays exactly the inputs used by the fuzz targets.

Install `cargo-fuzz` and the nightly toolchain, then run a target from the
repository root:

```sh
cargo +nightly fuzz run scripted_graph
cargo +nightly fuzz run serialized_graph
cargo +nightly fuzz run p0_state_roundtrip
cargo +nightly fuzz run p1_slice_lookup
cargo +nightly fuzz run p2_render_exports
```

Each target has a separate checked-in corpus. P0 includes rooted trees with
Δ and λ assets, dispatch and application cells, and a termination cell. P1
includes a shared child and a cyclic graph. The serialized graph seed is a
valid graph file generated through `Sodg::save`. The P2 seed is a graph script
with XML-sensitive labels and λ assets.

Each replay mode uses the same function as its `cargo-fuzz` target. Replay and
measure each corpus separately so the result identifies which target exercised
each library line:

```sh
cargo llvm-cov clean --workspace
cargo llvm-cov run --fail-under-lines 25 \
  --ignore-filename-regex 'examples/|src/bin/' \
  --summary-only --json \
  --output-path /tmp/sodg-p0-coverage.json \
  --example fuzz_corpus_replay -- p0_state_roundtrip fuzz/corpus/p0_state_roundtrip
python3 -c 'import json; d=json.load(open("/tmp/sodg-p0-coverage.json"))["data"][0]["files"]; f=[x for x in d if "/src/" in x["filename"] and "/src/bin/" not in x["filename"]]; c=sum(x["summary"]["lines"]["covered"] for x in f); n=sum(x["summary"]["lines"]["count"] for x in f); print(f"{c}/{n} ({c/n*100:.2f}%)")'
```

The report should be calculated over executable Rust lines under `src/`,
excluding `src/bin/`. This excludes test-only code and keeps the threshold
focused on the library implementation. Corpus replay measures reachable code
for the checked-in inputs. It does not measure a mutation campaign. Replace
`p0_state_roundtrip` and its corpus path with the target to be measured.

At this revision, the separate corpus replays measured:

| Target | Corpus entries | Covered library lines |
| --- | ---: | ---: |
| `scripted_graph` | 5 | 661/922 (71.69%) |
| `serialized_graph` | 1 | 478/922 (51.84%) |
| `p0_state_roundtrip` | 2 | 392/922 (42.52%) |
| `p1_slice_lookup` | 2 | 368/922 (39.91%) |
| `p2_render_exports` | 1 | 599/922 (64.97%) |

The total counts executable lines under `src/`, excluding `src/bin/`, examples,
and test-only code.

## Run until coverage stalls

Run the harnesses in ten-minute chunks. After each chunk, the script replays
the accumulated target corpus and measures executable library lines under
`src/`, excluding `src/bin/`, examples, and tests. It resets the no-gain count
whenever that corpus covers a new library line. It stops only after twelve
consecutive chunks with no increase, which is two hours without new line
coverage.

```sh
./fuzz/run_until_coverage_stalls.sh p0_state_roundtrip
./fuzz/run_until_coverage_stalls.sh p1_slice_lookup
./fuzz/run_until_coverage_stalls.sh p2_render_exports
```

The campaign uses libFuzzer fork mode with crash ignoring enabled. A discovered
crash is saved under `fuzz/artifacts/<target>/`, and fuzzing continues. Coverage
snapshots and the per-chunk history are written under `/tmp`. LeakSanitizer is
disabled because it cannot initialize in the ptraced execution environment;
AddressSanitizer remains enabled.

To run one ten-minute crash-tolerant chunk manually:

```sh
cargo +nightly fuzz run p0_state_roundtrip -- \
  -fork=1 -ignore_crashes=1 -max_total_time=600
```

The automation script applies this mode for every chunk and maintains the
two-hour coverage-stall condition. See the [libFuzzer fork-mode
documentation](https://llvm.googlesource.com/llvm-project/llvm/%2Bshow/refs/heads/main/docs/LibFuzzer.md#fork-mode).

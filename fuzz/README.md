# Fuzz targets

These `cargo-fuzz` targets follow public SODG execution paths:

- `scripted_graph` feeds arbitrary UTF-8-lossy input to `Script::from_str` and
  `Script::deploy_to`, then exercises graph lookup, slicing, inspection,
  serialization, and XML/DOT output.
- `serialized_graph` writes arbitrary bytes to a temporary file and calls
  `Sodg::load`; successfully loaded graphs go through the same read and render
  operations.

The shared target body lives in `examples/support/fuzz_target.rs`. The
`fuzz_corpus_replay` example calls the same functions, so the corpus coverage
measurement replays exactly the inputs used by the fuzz targets.

Install `cargo-fuzz` and the nightly toolchain, then run either target from the
repository root:

```sh
cargo +nightly fuzz run scripted_graph
cargo +nightly fuzz run serialized_graph
```

The seed corpus for `scripted_graph` covers every script command and continues
through graph traversal, slicing, merging, serialization, and rendering. The
serialized target has a valid graph file generated through `Sodg::save`.

To measure the initial `scripted_graph` corpus with `cargo-llvm-cov`:

```sh
cargo llvm-cov clean --workspace
cargo llvm-cov run --fail-under-lines 25 \
  --ignore-filename-regex 'examples/|src/bin/' \
  --summary-only --json \
  --output-path /tmp/sodg-scripted-corpus-coverage.json \
  --example fuzz_corpus_replay -- scripted_graph fuzz/corpus/scripted_graph
```

The report should be calculated over executable Rust lines under `src/`,
excluding `src/bin/`. This excludes test-only code and keeps the threshold
focused on the library implementation. At this revision, the five checked-in
script seeds cover 657 of 895 executable library lines (73.41%).

## Run until coverage stalls

Use the same library line-coverage metric for the stall criterion. Run the
fuzzer in ten-minute chunks so the corpus can be measured between chunks.
First replay the current corpus with the snapshot command below and record its
covered-line count as the baseline. Then run one ten-minute fuzzing chunk:

```sh
cargo +nightly fuzz run scripted_graph -- -max_total_time=600
```

After each chunk, replay the accumulated corpus and save a fresh coverage
snapshot:

```sh
cargo llvm-cov run --fail-under-lines 25 \
  --ignore-filename-regex 'examples/|src/bin/' \
  --summary-only --json \
  --output-path /tmp/sodg-fuzz-coverage.json \
  --example fuzz_corpus_replay -- scripted_graph fuzz/corpus/scripted_graph
python3 - /tmp/sodg-fuzz-coverage.json <<'PY'
import json
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
files = report["data"][0]["files"]
library = [
    item for item in files
    if "/src/" in item["filename"]
    and "/src/bin/" not in item["filename"]
]
covered = sum(item["summary"]["lines"]["covered"] for item in library)
total = sum(item["summary"]["lines"]["count"] for item in library)
print(f"{covered}/{total} ({covered / total * 100:.2f}%)")
PY
```

Record the covered-line count after each snapshot. Reset the unchanged counter
whenever it increases. Stop after twelve consecutive ten-minute chunks with no
increase, which gives a two-hour no-new-line-coverage window. Replace
`scripted_graph` with `serialized_graph` in both commands to measure that
target's corpus.

## Continue after a crash

For a separate crash-tolerant run, use libFuzzer fork mode and explicitly enable
crash ignoring:

```sh
cargo +nightly fuzz run scripted_graph -- \
  -fork=1 -ignore_crashes=1 -max_total_time=600
```

`-fork=1` runs each worker in a child process. `-ignore_crashes=1` makes the
manager save a crashing input and continue with other inputs; crash ignoring
is disabled by default. Fork mode is experimental in libFuzzer. To keep the
two-hour stall criterion, repeat this command in ten-minute chunks and measure
coverage after each chunk as described above. See the [libFuzzer fork-mode
documentation](https://llvm.googlesource.com/llvm-project/llvm/%2Bshow/refs/heads/main/docs/LibFuzzer.md#fork-mode).

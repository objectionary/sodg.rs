#!/usr/bin/env bash
# SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
# SPDX-License-Identifier: MIT

set -euo pipefail

target="${1:?usage: fuzz/run_until_coverage_stalls.sh <target>}"
case "$target" in
  p0_state_roundtrip|p1_slice_lookup|p2_render_exports) ;;
  *)
    printf 'unsupported target: %s\n' "$target" >&2
    exit 2
    ;;
esac

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

chunk_seconds=600
required_stalled_chunks=12
corpus="fuzz/corpus/$target"
report="/tmp/sodg-${target}-coverage.json"
history="/tmp/sodg-${target}-coverage-history.tsv"

# LeakSanitizer cannot initialize in the ptraced execution environment.
export ASAN_OPTIONS="${ASAN_OPTIONS:+${ASAN_OPTIONS}:}detect_leaks=0"

coverage_snapshot() {
  CARGO_NET_OFFLINE=true cargo llvm-cov clean --workspace >/dev/null || return
  CARGO_NET_OFFLINE=true cargo llvm-cov run \
    --fail-under-lines 25 \
    --ignore-filename-regex 'examples/|src/bin/' \
    --summary-only --json \
    --output-path "$report" \
    --example fuzz_corpus_replay -- "$target" "$corpus" >/dev/null || return
  python3 - "$report" <<'PY'
import json
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    files = json.load(source)["data"][0]["files"]
library = [
    item for item in files
    if "/src/" in item["filename"] and "/src/bin/" not in item["filename"]
]
covered = sum(item["summary"]["lines"]["covered"] for item in library)
total = sum(item["summary"]["lines"]["count"] for item in library)
print(covered, total)
PY
}

snapshot="$(coverage_snapshot)"
read -r best total <<< "$snapshot"
stalled_chunks=0
printf 'target=%s initial_coverage=%s/%s\n' "$target" "$best" "$total"
printf 'target\tcovered\ttotal\tbest\tno_gain_chunks\n' > "$history"
printf '%s\t%s\t%s\t%s\t%s\n' "$target" "$best" "$total" "$best" 0 >> "$history"

while (( stalled_chunks < required_stalled_chunks )); do
  cargo +nightly fuzz run "$target" -- \
    -fork=1 -ignore_crashes=1 -max_total_time="$chunk_seconds"

  snapshot="$(coverage_snapshot)"
  read -r covered total <<< "$snapshot"
  if (( covered > best )); then
    best="$covered"
    stalled_chunks=0
  else
    ((stalled_chunks += 1))
  fi
  printf '%s\t%s\t%s\t%s\t%s\n' \
    "$target" "$covered" "$total" "$best" "$stalled_chunks" >> "$history"
  printf 'target=%s coverage=%s/%s best=%s unchanged_chunks=%s/%s\n' \
    "$target" "$covered" "$total" "$best" \
    "$stalled_chunks" "$required_stalled_chunks"
done

printf 'stopped: %s consecutive 10-minute chunks without new covered lines\n' \
  "$required_stalled_chunks"
printf 'coverage history: %s\n' "$history"

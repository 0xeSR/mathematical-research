#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
export PATH="$HOME/.elan/bin:$PATH"
mathlib_commit=db584cd6d46c92f209a44c0f1c829460d327499d

if [ -n "${MERINO_WELSH_LEAN_ENV:-}" ]; then
  cd "$MERINO_WELSH_LEAN_ENV"
  mathlib_dir="$PWD"
else
  cd "$root"
  mathlib_dir=".lake/packages/mathlib"
  if [ ! -f lake-manifest.json ]; then
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
  fi
fi
if [ "$(git -C "$mathlib_dir" rev-parse HEAD)" != "$mathlib_commit" ] ||
    ! git -C "$mathlib_dir" diff --quiet HEAD; then
  echo "Expected an unmodified Mathlib checkout at $mathlib_commit." >&2
  exit 1
fi

version="$(lake env lean --version)"
printf '%s\n' "$version"
case "$version" in
  'Lean (version 4.33.0,'*) ;;
  *) echo 'Expected Lean 4.33.0.' >&2; exit 1 ;;
esac

while IFS= read -r module; do
  imports+=("$module")
  targets+=("+$module")
done < <(sed -n 's/^import \(Mathlib\.[^ ]*\)$/\1/p' "$root/lean/MerinoWelsh.lean")
if ! lake --no-cache --no-build build "${targets[@]}"; then
  lake exe cache get "${imports[@]}" || lake --no-cache build "${targets[@]}"
fi

lake env lean -DwarningAsError=true --root="$root/lean" \
  -o "$work/MerinoWelsh.olean" "$root/lean/MerinoWelsh.lean" | tee "$work/axioms.log"
python3 - "$root/lean/MerinoWelsh.lean" "$work/axioms.log" <<'PY'
import re
import sys
from pathlib import Path

source, log = (Path(name).read_text() for name in sys.argv[1:])
expected = set(re.findall(r"^#print axioms (\S+)", source, re.M))
found = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", log, re.M))
found.update((name, "") for name in re.findall(r"^'([^']+)' does not depend on any axioms$", log, re.M))
assert expected and expected == found.keys(), (expected, found)
for name, axioms in found.items():
    assert set(filter(None, axioms.split(", "))) <= {"propext", "Classical.choice", "Quot.sound"}, (name, axioms)
print(f"PASS: transitive axiom audit for {len(found)} Lean theorems")
PY
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lake env leanchecker -v MerinoWelsh
echo "PASS: kernel replay for MerinoWelsh"
python3 "$root/verification/verify_merino_welsh.py"
if [ "${1:-}" = "--screen" ]; then
  "${CXX:-c++}" -O3 -std=c++17 "$root/verification/search_paired_cores.cpp" -o "$work/screen"
  "$work/screen" | tee "$work/screen.log"
  diff -u "$root/verification/paired-core-search.log" "$work/screen.log"
fi

#!/usr/bin/env bash
# Requires Git, Python 3 and Lean (via elan or a matching toolchain on PATH).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
LOG="$ROOT/verification"
mkdir -p "$LOG"
export PATH="$HOME/.elan/bin:$PATH"
for cmd in git lake python3; do
  command -v "$cmd" >/dev/null || { echo "Missing prerequisite: $cmd" >&2; exit 1; }
done
REPO="${HADWIGER_ARCHIVE_DIR:-$LOG/hadwiger-counterexample}"
ARCHIVE_COMMIT=7681499cc08e2ba78b6470d47d2983fdf3fbaed8
MATHLIB_COMMIT=db584cd6d46c92f209a44c0f1c829460d327499d
if [ ! -d "$REPO/.git" ]; then
  mkdir -p "$REPO"
  git -C "$REPO" init -q
fi
if ! git -C "$REPO" rev-parse --verify HEAD >/dev/null 2>&1; then
  git -C "$REPO" fetch --depth 1 \
    https://github.com/EdouardBonnet/hadwiger-counterexample.git "$ARCHIVE_COMMIT"
  git -C "$REPO" checkout --detach FETCH_HEAD
fi
if [ "$(git -C "$REPO" rev-parse HEAD)" != "$ARCHIVE_COMMIT" ] ||
    ! git -C "$REPO" diff --quiet HEAD; then
  echo "Expected an unmodified checkout of $ARCHIVE_COMMIT in $REPO" >&2
  exit 1
fi
printf '%s\n' "$ARCHIVE_COMMIT" > "$LOG/archive-commit.txt"
cd "$REPO/proofs"
cat lean-toolchain | tee "$LOG/lean-toolchain.txt"
if [ ! -f lake-manifest.json ]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
fi
lake env lean --version | tee "$LOG/lean-version.txt"
case "$(cat "$LOG/lean-version.txt")" in
  'Lean (version 4.33.0,'*) ;;
  *) echo 'Expected Lean 4.33.0' >&2; exit 1 ;;
esac
if [ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != "$MATHLIB_COMMIT" ] ||
    ! git -C .lake/packages/mathlib diff --quiet HEAD; then
  echo "Expected an unmodified Mathlib checkout of $MATHLIB_COMMIT" >&2
  exit 1
fi
cp lake-manifest.json "$LOG/archive-lake-manifest.json"

construction=Lax342547Proofs.Construction
minor=Lax342547Proofs.Upstream.OAI.Combinatorics.HadwigerMatching.MinorBound
if ! lake --no-cache --no-build build "$construction" "$minor"; then
  lake exe cache get || true
  lake --no-cache build "$construction" "$minor"
fi
mkdir -p .lake/build/lib/lean
modules=(StrongEdgeColouring StrongEdgeGraph StrongEdgeCounterexample)
{
  for module in "${modules[@]}"; do
    lake env lean -DwarningAsError=true --root="$ROOT/lean" \
      -o ".lake/build/lib/lean/$module.olean" "$ROOT/lean/$module.lean"
  done
} 2>&1 | tee "$LOG/axiom-audit.log"
python3 - "$ROOT/lean" "$LOG/axiom-audit.log" <<'PYTHON'
import re
import sys
from pathlib import Path
sources, output = Path(sys.argv[1]), Path(sys.argv[2]).read_text()
expected = {
    name
    for source in sources.glob("*.lean")
    for name in re.findall(r"^#print axioms (\S+)$", source.read_text(), re.M)
}
reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if not expected or {name for name, _ in reports} != expected:
    raise SystemExit("Incomplete axiom audit.")
for name, axioms in reports:
    if set(map(str.strip, axioms.split(","))) - allowed:
        raise SystemExit(f"Unexpected axioms in {name}: {axioms}")
print(f"PASS: {len(expected)} declarations use only standard Lean axioms.")
PYTHON
{
  for module in "${modules[@]}" "$construction" "$minor"; do
    lake env leanchecker -v "$module" || exit 1
  done
  echo 'PASS: Kernel replay completed for the strong edge-colouring counterexamples.'
} 2>&1 | tee "$LOG/kernel-replay.log"

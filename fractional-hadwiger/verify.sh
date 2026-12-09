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
cache_ready=no
if lake --no-cache --no-build build Mathlib > "$LOG/cache.log" 2>&1 ||
    lake exe cache get >> "$LOG/cache.log" 2>&1; then
  cache_ready=yes
else
  echo 'Mathlib cache unavailable. Lake will build missing modules locally.' >&2
fi

mkdir -p .lake/build/lib/lean
check_module() {
  lake env lean -DwarningAsError=true --root="$ROOT/lean" \
    -o ".lake/build/lib/lean/$1.olean" "$ROOT/lean/$1.lean" \
    2>&1 | tee "$LOG/$2-build.log"
}

# The new local modules depend only on Mathlib. They can be checked while the
# construction's independent import graph builds.
( lake --no-cache build Lax342547Proofs.Construction 2>&1 | tee "$LOG/construction-build.log" ) &
construction_pid=$!
if [ "$cache_ready" = yes ]; then
  if ! (check_module FractionalHadwigerCore core && check_module FractionalHadwigerExtrema extrema); then
    wait "$construction_pid" || true
    exit 1
  fi
  wait "$construction_pid"
else
  wait "$construction_pid"
  check_module FractionalHadwigerCore core
  check_module FractionalHadwigerExtrema extrema
fi
check_module FractionalHadwiger final
python3 "$ROOT/verification/check_axioms.py" | tee "$LOG/axiom-audit.log"
(
  lake env leanchecker -v FractionalHadwiger FractionalHadwigerCore \
    FractionalHadwigerExtrema Lax342547Proofs.Construction &&
  echo 'PASS: Kernel replay completed for all four modules.'
) 2>&1 | tee "$LOG/kernel-replay.log"
echo 'PASS: Both conjecture negations passed kernel replay and the transitive axiom audit.'

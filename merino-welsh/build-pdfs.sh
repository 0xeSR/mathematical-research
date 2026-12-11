#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p reports
for source in manuscripts/*.md; do
  name="$(basename "$source" .md)"
  pandoc --from=markdown+tex_math_single_backslash --standalone "$source" -o "reports/$name.tex"
  tectonic --outdir reports "reports/$name.tex"
done

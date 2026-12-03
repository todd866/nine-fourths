#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

if ! command -v xelatex >/dev/null 2>&1 && [ -d /Library/TeX/texbin ]; then
  PATH="/Library/TeX/texbin:$PATH"
fi

pandoc EXPLAINED.md -o EXPLAINED.pdf \
  --pdf-engine=xelatex \
  -V geometry:margin=2.4cm \
  -V fontsize=11pt \
  -V mainfont="Helvetica Neue" \
  -V monofont="Menlo"

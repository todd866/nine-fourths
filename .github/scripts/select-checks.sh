#!/usr/bin/env bash
# Print GitHub step outputs. Candidates are successful Verify pushes to main,
# newest first. A PR can inherit verification only from an ancestor of its base.
set -euo pipefail
event=${1:?event}
anchor=${2:?anchor}
candidates=${3:?candidate file}
base=''
if [[ "$event" == push || "$event" == pull_request ]] && [[ -r "$candidates" ]] &&
   git merge-base --is-ancestor "$anchor" HEAD 2>/dev/null; then
  while IFS= read -r sha; do
    if [[ "$sha" =~ ^[0-9a-f]{40}$ ]] && git merge-base --is-ancestor "$sha" "$anchor" 2>/dev/null; then
      base=$sha
      break
    fi
  done < "$candidates"
fi

all='' core=false mathlib=false pulse=false hangs=false rust=false python=false workboard=false
if [[ -z "$base" ]]; then
  echo "Full verification (manual run or no verified ancestor available)." >&2
  all=true
else
  echo "Checking changes since successful main push $base." >&2
  paths=$(mktemp)
  trap 'rm -f "$paths"' EXIT
  git diff --no-renames --name-only -z "$base" HEAD > "$paths"
  while IFS= read -r -d '' path; do
    case "$path" in
      .github/workflows/verify.yml|.github/scripts/select-checks.sh) all=true ;;
      lean/mathlib/lean-toolchain) core=true; mathlib=true ;;
      lean/core/*.lean|lean/core/*.sh|lean/core/*.py) core=true ;;
      lean/mathlib/*.lean|lean/mathlib/verify.sh|lean/mathlib/lake*) mathlib=true ;;
      lean/pulse/*) pulse=true ;;
      lean/dimensional-unification/*) hangs=true ;;
      rust/*.rs|rust/Cargo.*|rust/.cargo/*|rust/rust-toolchain*) rust=true ;;
      checks/*.py) python=true ;;
      tools/*.py|tests/*) workboard=true ;;
    esac
  done < "$paths"
fi
echo "core=${all:-$core}"
echo "mathlib=${all:-$mathlib}"
echo "pulse=${all:-$pulse}"
echo "hangs=${all:-$hangs}"
echo "rust=${all:-$rust}"
echo "python=${all:-$python}"
echo "workboard=${all:-$workboard}"

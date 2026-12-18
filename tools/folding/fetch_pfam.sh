#!/bin/sh
# Cache a Pfam alignment outside the repository, for tools/folding/triplet_order.py.
#
#   tools/folding/fetch_pfam.sh PF00014 [seed|full]
#
# Alignments come from InterPro, which serves Pfam. They are data, not code: they
# land in their own directory ($FOLDING_STATE, default ~/.local/state/folding) and
# nothing in this repository reads them except by a path given on the command line.
set -eu

acc=${1:?usage: fetch_pfam.sh PFxxxxx [seed|full]}
kind=${2:-full}
state=${FOLDING_STATE:-$HOME/.local/state/folding}
mkdir -p "$state"
out="$state/${acc}_${kind}.sto.gz"

if [ -s "$out" ]; then
  echo "already cached: $out"
  exit 0
fi

url="https://www.ebi.ac.uk/interpro/wwwapi/entry/pfam/${acc}/?annotation=alignment:${kind}"
curl -sS -m 600 --retry 3 --retry-delay 5 -o "$out.part" -w '%{http_code} %{size_download}\n' "$url"
# InterPro serves a gzip stream; a JSON body means the accession or kind is wrong.
if [ "$(head -c 2 "$out.part" | od -An -tx1 | tr -d ' \n')" != "1f8b" ]; then
  echo "not a gzip alignment (bad accession or kind?):" >&2
  head -c 200 "$out.part" >&2
  rm -f "$out.part"
  exit 1
fi
mv "$out.part" "$out"
echo "$out"
gzip -t "$out" && zcat "$out" | grep -c '^' | sed 's/^/lines: /'

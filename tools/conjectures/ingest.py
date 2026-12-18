#!/usr/bin/env python3
"""Fetch and parse the Claude Conjectures catalogue into structured local records.

The catalogue (https://conjectures.claude.com/) publishes no licence, so its text
is cached and parsed outside the repository, under
~/.local/state/conjectures/ by default. The repository keeps only this script,
the coding schema and our own codings.

    python3 tools/conjectures/ingest.py            # fetch missing pages, parse all
    python3 tools/conjectures/ingest.py --offline  # parse the cache only

Output: STATE/entries.jsonl, one JSON object per entry:
  id, url, title, outcome, significance, summary,
  evidence: [{claim, text, limitations, data, inputs, method}],
  followups: [str], data_sources: [str]
"""
from __future__ import annotations

import argparse
import html
import json
import os
import re
import sys
import time
import urllib.request
from pathlib import Path

BASE = "https://conjectures.claude.com"
STATE = Path(os.environ.get("CONJECTURES_STATE", Path.home() / ".local/state/conjectures"))
UA = "nine-fourths-research-ingest/1.0 (polite, cached, 1 req/s)"


def fetch(path: str, dest: Path, delay: float) -> str:
    if dest.exists() and dest.stat().st_size > 0:
        return dest.read_text()
    req = urllib.request.Request(BASE + path, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=30) as r:
        text = r.read().decode("utf-8")
    dest.write_text(text)
    time.sleep(delay)
    return text


def to_text(fragment: str) -> str:
    fragment = re.sub(r"<(p|li|figcaption|br|div)[^>]*>", "\n", fragment)
    t = html.unescape(re.sub(r"<[^>]+>", "", fragment))
    return re.sub(r"[ \t]+", " ", re.sub(r"\n\s*\n+", "\n", t)).strip()


def strip_noise(page: str) -> str:
    page = re.sub(r"<script.*?</script>|<style.*?</style>|<noscript.*?</noscript>", "", page, flags=re.S)
    m = re.search(r'<main[^>]*>(.*)</main>', page, flags=re.S)
    return m.group(1) if m else page


def split_headings(body: str, level: int) -> list[tuple[str, str]]:
    """Split on <hN>; return [(heading_text, content_html)], with a leading ('', pre)."""
    parts = re.split(rf"<h{level}[^>]*>(.*?)</h{level}>", body, flags=re.S)
    out = [("", parts[0])]
    for i in range(1, len(parts), 2):
        out.append((to_text(parts[i]), parts[i + 1]))
    return out


LABELS = ("Limitations.", "Data", "Inputs", "Method")


def parse_evidence_block(claim: str, content: str) -> dict:
    text = to_text(content)
    rec = {"claim": claim, "text": "", "limitations": "", "data": "", "inputs": "", "method": ""}
    # Paragraph-level labels: each label begins a line.
    cur = "text"
    for line in text.split("\n"):
        s = line.strip()
        for lab in LABELS:
            if s.startswith(lab + " ") or s == lab:
                cur = lab.rstrip(".").lower()
                s = s[len(lab):].strip()
                break
        rec[cur] = (rec[cur] + "\n" + s).strip() if s else rec[cur]
    return rec


def parse_entry(eid: int, page: str) -> dict:
    body = strip_noise(page)
    h1 = re.search(r"<h1[^>]*>(.*?)</h1>", body, flags=re.S)
    title = to_text(h1.group(1)) if h1 else ""
    status = ""
    m = re.match(r"(Experimentally supported|Refuted|Confirmed)\s*:\s*(.*)", title, flags=re.S)
    if m:
        status, title = m.group(1), m.group(2).strip()
    entry = {"id": eid, "url": f"{BASE}/genome-gazing/{eid}", "title": title, "status": status,
             "outcome": "", "significance": "", "summary": "", "evidence": [], "followups": [],
             "data_sources": []}
    sections = split_headings(body, 2)
    for head, content in sections[1:]:
        h = head.lower()
        if h == "outcome":
            entry["outcome"] = to_text(content)
        elif h.startswith("significance"):
            entry["significance"] = to_text(content)
        elif h == "summary":
            entry["summary"] = to_text(content)
        elif h.startswith("supporting evidence"):
            for claim, c in split_headings(content, 3)[1:]:
                entry["evidence"].append(parse_evidence_block(claim, c))
        elif h.startswith("potential follow"):
            subs = split_headings(content, 3)
            entry["followups"] = [k for k, _ in subs[1:]] or [l for l in to_text(content).split("\n") if l]
        elif h == "data":
            entry["data_sources"] = [k for k, _ in split_headings(content, 3)[1:]]
    return entry


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--offline", action="store_true")
    ap.add_argument("--delay", type=float, default=1.0)
    args = ap.parse_args()
    raw = STATE / "raw"
    raw.mkdir(parents=True, exist_ok=True)
    idx_path = raw / "index.html"
    index = idx_path.read_text() if args.offline else fetch("/genome-gazing", idx_path, args.delay)
    ids = []
    for m in re.finditer(r'href="/genome-gazing/(\d+)"><span>(.*?)</span>', index):
        if int(m.group(1)) not in ids:
            ids.append(int(m.group(1)))
    entries = []
    for n, eid in enumerate(ids):
        dest = raw / f"{eid}.html"
        if args.offline and not dest.exists():
            continue
        try:
            page = fetch(f"/genome-gazing/{eid}", dest, args.delay)
        except Exception as e:  # keep going; report at the end
            print(f"fetch {eid}: {e}", file=sys.stderr)
            continue
        entries.append(parse_entry(eid, page))
        if n % 25 == 0:
            print(f"{n}/{len(ids)}", file=sys.stderr)
    out = STATE / "entries.jsonl"
    with out.open("w") as f:
        for e in entries:
            f.write(json.dumps(e, ensure_ascii=False) + "\n")
    print(f"{len(entries)} of {len(ids)} entries -> {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

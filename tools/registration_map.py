#!/usr/bin/env python3
"""Build a scoped SQLite map and trace shortest Lean dependency paths."""
import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
GUIDE = ROOT / "docs/REGISTRATION_MAP.md"
DB = ROOT / ".lake/registration.sqlite"
LINK = re.compile(r"\[([^]]+)\]\(\.\./((?:lean/mathlib|checks)/[^)]+\.lean)#L(\d+)\)")

SCHEMA = """
PRAGMA foreign_keys=ON;
CREATE TABLE snapshot(head TEXT, baseline TEXT);
CREATE TABLE item(id INTEGER PRIMARY KEY, name TEXT UNIQUE NOT NULL, kind TEXT,
                  module TEXT, line INTEGER, file_status TEXT, url TEXT);
CREATE TABLE edge(src INTEGER REFERENCES item, dst INTEGER REFERENCES item,
                  evidence TEXT CHECK(evidence IN ('statement','body')),
                  PRIMARY KEY(src,dst));
CREATE INDEX reverse_lookup ON edge(dst);
CREATE TABLE guide(id INTEGER PRIMARY KEY REFERENCES item, topic TEXT,
                   conclusion TEXT, limits TEXT);
CREATE VIEW reading AS SELECT * FROM guide JOIN item USING(id);
CREATE VIEW dependencies AS
  SELECT a.name AS uses_from, b.name AS depends_on, evidence, b.url AS target
  FROM edge JOIN item a ON src=a.id JOIN item b ON dst=b.id;
"""


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def build(path, export, baseline):
    head = git("rev-parse", "HEAD")
    base = git("rev-parse", "--verify", baseline + "^{commit}")
    rows = sorted((json.loads(s) for s in export.read_text().splitlines()),
                  key=lambda r: r["name"])
    names = {r["name"]: i for i, r in enumerate(rows)}
    files = {}
    locations = defaultdict(list)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        new = Path(tmp) / "map.db"
        con = sqlite3.connect(new)
        con.executescript(SCHEMA)
        con.execute("INSERT INTO snapshot VALUES (?,?)", (head, base))
        for i, r in enumerate(rows):
            module = r["module"]
            if module in {"SpineOrbit", "SpineCompact", "SpineFlowSignal", "SpineDilation",
                          "SpineCutBudget", "SpineInvariant"}:
                file = f"checks/{module}.lean"
            else:
                file = "lean/mathlib/" + module.replace(".", "/") + ".lean"
            if file not in files:
                blob = git("rev-parse", f"{head}:{file}")
                if git("hash-object", file) != blob:
                    raise ValueError(f"Uncommitted source {file}")
                prior = git("ls-tree", base, "--", file)
                status = ("absent" if not prior else
                          "identical" if prior.split()[2] == blob else "changed")
                files[file] = status, (ROOT / file).read_text().splitlines()
            status, lines = files[file]
            line = r["line"]
            if not 1 <= line <= len(lines):
                raise ValueError(f"Invalid source range for {r['name']}")
            locations[file, line].append(r["name"])
            url = f"https://github.com/todd866/nine-fourths/blob/{head}/{file}#L{line}"
            con.execute("INSERT INTO item VALUES (?,?,?,?,?,?,?)",
                        (i, r["name"], r["kind"], r["module"], line, status, url))
        con.executemany("INSERT INTO edge VALUES (?,?,?)",
                        ((i, names[target], evidence) for i, row in enumerate(rows)
                         for target, evidence in row["links"]))
        # The guide is the single source of the human interpretation.
        for row in GUIDE.read_text().splitlines():
            if not row.startswith("| ") or row in {
                    "| --- | --- | --- | --- |",
                    "| Topic | Lean result | What follows | Inputs and limits |"}:
                continue
            topic, anchor, result, limits = map(str.strip, row.strip("|").split("|"))
            match = LINK.fullmatch(anchor)
            if not match:
                raise ValueError(f"Invalid guide link {anchor}")
            suffix, file, line = match.groups()
            hits = [n for n in locations[file, int(line)] if n.endswith("." + suffix)]
            if len(hits) != 1 or suffix.split(".")[-1] not in files[file][1][int(line)-1]:
                raise ValueError(f"Stale guide link {anchor}")
            if rows[names[hits[0]]]["kind"] != "theorem":
                raise ValueError(f"Expected theorem {anchor}")
            con.execute("INSERT INTO guide VALUES (?,?,?,?)",
                        (names[hits[0]], topic, result, limits))
        for table in ("item", "edge", "guide"):
            count = con.execute(f"SELECT count(*) FROM {table}").fetchone()[0]
            print(table, count)
            if not count:
                raise ValueError(f"Empty {table}")
        if con.execute("PRAGMA integrity_check").fetchone() != ("ok",):
            raise ValueError("Database failed integrity check")
        con.commit()
        con.close()
        new.replace(path)


def route(con, start, end, *, common=False):
    names = dict(con.execute("SELECT id,name FROM item"))

    def resolve(suffix):
        found = [i for i, name in names.items()
                 if name == suffix or name.endswith("." + suffix)]
        if len(found) != 1:
            raise SystemExit(f"{suffix} matched {len(found)} declarations. Use a unique suffix.")
        return found[0]

    src, dst = resolve(start), resolve(end)
    def search(root, stop=None):
        todo, prior, depth = deque([root]), {root: None}, {root: 0}
        while todo and stop not in prior:
            cur = todo.popleft()
            for nxt, kind in con.execute(
                    "SELECT dst,evidence FROM edge WHERE src=? ORDER BY dst", (cur,)):
                if nxt not in prior:
                    prior[nxt] = cur, kind
                    depth[nxt] = depth[cur] + 1
                    todo.append(nxt)
        return prior, depth

    def show(root, target, prior):
        trail = []
        while target != root:
            prev, kind = prior[target]
            trail.append(f"  [{kind}] {names[target]}")
            target = prev
        print(names[root], *reversed(trail), sep="\n")

    if common:
        left, a = search(src)
        right, b = search(dst)
        theorems = {i for i, in con.execute("SELECT id FROM item WHERE kind='theorem'")}
        shared = (theorems & a.keys() & b.keys()) - {src, dst}
        if not shared:
            raise SystemExit("No shared theorem dependency in this export.")
        best = min(shared, key=lambda i: (a[i] + b[i], max(a[i], b[i]), names[i]))
        show(src, best, left)
        show(dst, best, right)
        return

    prior, _ = search(src, dst)
    if dst not in prior:
        raise SystemExit("No directed dependency path in this export.")
    show(src, dst, prior)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=DB)
    cmds = parser.add_mutually_exclusive_group(required=True)
    cmds.add_argument("--build", type=Path, metavar="JSONL")
    cmds.add_argument("--find", metavar="TEXT")
    cmds.add_argument("--route", nargs=2, metavar=("FROM", "TO"))
    cmds.add_argument("--common", nargs=2, metavar=("LEFT", "RIGHT"),
                      help="show both paths to a shared theorem with minimum total distance")
    parser.add_argument("--baseline", default="origin/main")
    args = parser.parse_args()
    if args.build:
        build(args.db, args.build, args.baseline)
        return
    con = sqlite3.connect(args.db.resolve().as_uri() + "?mode=ro", uri=True)
    if args.common:
        route(con, *args.common, common=True)
    elif args.route:
        route(con, *args.route)
    else:
        for name, result, limits, url in con.execute("""
            SELECT name, conclusion, limits, url FROM item LEFT JOIN guide USING(id)
            WHERE instr(lower(name || ' ' || coalesce(topic || ' ' || conclusion ||
                  ' ' || limits, '')),lower(?)) > 0
            ORDER BY topic IS NULL, name LIMIT 40""", (args.find,)):
            print(name, result or "", limits or "", url, sep="\n")


if __name__ == "__main__":
    main()

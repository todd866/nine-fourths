"""Audit the built registration spine. Run with lake env python3 from lean/mathlib."""
# Export checks adapted from registration-clocks/scripts/replay-windows.py (8291d60).
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def sha(path):
    out = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            out.update(chunk)
    return out.hexdigest()


def check(data, names, env):
    cfg = data.parent / "config.json"
    cfg.write_text(json.dumps(dict(
        export_file_path=str(data), use_stdin=False, permitted_axioms=AXIOMS,
        unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
        print_success_message=True, pp_declars=names, pp_to_stdout=True,
        pp_options={"proofs": False, "width": 100})))
    return subprocess.run(["nanoda_bin", cfg], cwd=data.parent, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def negative(data, names, env):
    # In a temporary copy only, replace the final proof by the closed sort Prop.
    with data.open("rb") as f:
        prop = next(obj["ie"] for obj in map(json.loads, itertools.islice(f, 10000))
                    if obj.get("sort") == 0)
    bad = data.parent / "bad.export"
    shutil.copyfile(data, bad)
    with bad.open("r+b") as f:
        f.seek(-4096, 2)
        line = f.read().splitlines()[-1]
        last = json.loads(line)
        require("thm" in last and last["thm"]["value"] != prop, "Unexpected final theorem")
        last["thm"]["value"] = prop
        f.seek(-len(line)-1, 2)
        f.write(json.dumps(last, separators=(",", ":")).encode()+b"\n")
        f.truncate()
    r = check(bad, names, env)
    require(r.returncode and "assertion failed: self.def_eq" in r.stdout
            and "declarations with no errors" not in r.stdout, r.stdout[-1000:])
    print("Corrupted proof rejected by type mismatch.")


def replay(folder, names):
    env = dict(os.environ, RAYON_NUM_THREADS="1")
    data = folder / "clock.export"
    with data.open("xb") as f:
        subprocess.run(["leanexport", "Unification.RegistrationSpine", "--", *names], stdout=f, env=env,
                       cwd=folder, check=True)
    print("Lean export SHA256", sha(data), flush=True)
    result = check(data, names, env)
    found = re.search(r"Checked [1-9][0-9]* declarations with no errors", result.stdout)
    require(not result.returncode and found, result.stdout[-1200:])
    # Nanoda prints universe binders after polymorphic declaration names.
    for name in names:
        require(re.search(r"^theorem "+re.escape(name)+r"(?:\.\{[\w, ]+\})?\s", result.stdout, re.M), "Missing "+name)
    print(f"{len(names)} targets. Nanoda", found.group(), flush=True)
    negative(data, names, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nanoda", action="store_true", help="export and independently check proofs")
    opts = parser.parse_args()
    root = Path(__file__).resolve().parents[1] / "lean/mathlib/Unification/RegistrationSpine"
    names = []
    for src in [*sorted(root.glob("*.lean")), root.with_suffix(".lean")]:
        body = src.read_text()
        require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b", body), str(src))
        targets = re.findall(r"^#print axioms ([\w.']+)\s*$", body, re.M)
        declarations = re.findall(r"^(?:theorem|lemma) ([\w.']+)", body, re.M)
        require(sorted(n.split(".")[-1] for n in targets) == sorted(declarations), src.name)
        names.extend(n if "." in n else src.stem+"."+n for n in targets)
    require(len(names) == len(set(names)) >= 342, "Incomplete or duplicate targets")
    commands = "import Unification.RegistrationSpine\n" + "".join("#print axioms "+n+"\n" for n in names)
    log = subprocess.check_output(["lean", "--stdin"], input=commands, text=True)
    audits = re.findall(r"^'([\w.']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log, re.M)
    require(sorted(n for n, _ in audits) == sorted(names), "Incomplete axiom report")
    for name, listing in audits:
        require({a.strip() for a in listing.split(",") if a.strip()} <= set(AXIOMS), name)
    print(len(names), "Lean axiom audits passed", flush=True)
    if opts.nanoda:
        with tempfile.TemporaryDirectory() as temp:
            replay(Path(temp), names)


if __name__ == "__main__":
    main()

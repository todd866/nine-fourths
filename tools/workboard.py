#!/usr/bin/env python3
"""Show changed paths and overlaps across linked worktrees and optionally a mapped peer clone."""

import argparse
from collections import defaultdict
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys


def git(repo, *args):
    command = ["git", "--no-optional-locks", "--literal-pathspecs", "-c", "core.fsmonitor=false",
               "-C", str(repo), *args]
    result = subprocess.run(command, capture_output=True,
                            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})
    if result.returncode:
        raise ValueError(os.fsdecode(result.stderr).strip() or f"git {args[0]} failed")
    return result.stdout


def shown(value):
    return value if value.isprintable() else ascii(value)


def worktrees(repo):
    records = git(repo, "worktree", "list", "--porcelain", "-z").split(b"\0\0")
    for record in records:
        if record:
            fields = {}
            for field in record.split(b"\0"):
                name, _, value = os.fsdecode(field).partition(" ")
                fields[name] = value
            yield fields


def path_filter(value):
    path = PurePosixPath(value)
    if path.is_absolute() or ".." in path.parts:
        raise argparse.ArgumentTypeError("use a repository-relative path")
    return "" if path == PurePosixPath(".") else str(path)


def suffix(path, prefix):
    """Return the part below a component-aligned prefix, or None if outside it."""
    if not prefix:
        return path
    if path == prefix:
        return ""
    if path.startswith(prefix + "/"):
        return path[len(prefix) + 1:]
    return None


def joined(prefix, tail):
    return "/".join(part for part in (prefix, tail) if part)


def mapping(value):
    source, sep, target = value.partition("=")
    if not sep or not source or not target:
        raise argparse.ArgumentTypeError("supply PEER_PREFIX=HERE_PREFIX (use . for the root)")
    return path_filter(source), path_filter(target)


def scoped_maps(maps, scope):
    """Intersect mappings with a primary-repository prefix before asking Git for changes."""
    result = []
    for source, target in maps:
        tail = suffix(scope, target)
        if tail is not None:
            result.append((joined(source, tail), scope))
        elif suffix(target, scope) is not None:
            result.append((source, target))
    return result


def scan_worktree(root, head, base, roots, prefixes):
    specs = [prefix for prefix in prefixes if prefix]
    changes = defaultdict(list)
    errors = []
    if base:
        try:
            committed = git(root, "diff", "--no-renames", "--name-only", "-z",
                            "--no-ext-diff", f"{base}...{head}", "--", *specs)
            for item in committed.split(b"\0"):
                if item:
                    changes[os.fsdecode(item)].append("committed")
        except ValueError as exc:
            errors.append(f"Branch comparison unavailable: {exc}")
    try:
        dirty = git(root, "status", "--porcelain=v1", "-z", "--no-renames",
                    "--untracked-files=all", "--", *specs)
        for item in dirty.split(b"\0"):
            if item:
                name = os.fsdecode(item[3:])
                # Nested linked checkouts can appear as untracked directories.
                if item[:2] == b"??" and root / name in roots:
                    continue
                changes[name].append("working " + item[:2].decode("ascii"))
    except ValueError as exc:
        errors.append(f"Working status unavailable: {exc}")
    return changes, errors


def inspect(repo, ref, maps, group, compact, owners):
    print(f"{group}: {shown(str(Path(repo).resolve()))}")
    if not maps:
        print("  No mapped paths in scope")
        return True
    entries = list(worktrees(repo))
    roots = {Path(entry["worktree"]) for entry in entries}
    complete = True
    try:
        base = git(repo, "rev-parse", "--verify", "--end-of-options",
                   f"{ref}^{{commit}}").decode("ascii").strip()
        print(f"Branch changes since the merge base with {shown(ref)} ({base[:10]})")
    except ValueError as exc:
        base = None
        complete = False
        print(f"Comparison ref {shown(ref)} unavailable: {shown(str(exc))}. "
              "Showing working changes only.")

    visited = 0
    for entry in entries:
        if "bare" in entry:
            continue
        root = Path(entry["worktree"])
        branch = entry.get("branch", "").removeprefix("refs/heads/") or "(detached)"
        head = entry["HEAD"]
        label = f"{shown(branch)} @ {shown(str(root))}"
        if not root.is_dir() or "prunable" in entry:
            print(f"\n{label}: worktree unavailable")
            complete = False
            continue
        visited += 1
        changes, errors = scan_worktree(root, head, base, roots, [src for src, _ in maps])
        paths = {}
        for name, statuses in changes.items():
            for src, dst in maps:
                tail = suffix(name, src)
                if tail is not None:
                    paths[joined(dst, tail)] = statuses
                    break
        if compact and not paths and not errors:
            continue
        print(f"\n{label} [{head[:10]}]")
        for path in sorted(paths):
            print(f"  {' + '.join(paths[path]):<23} {shown(path)}")
            owners[path].append(label)
        if errors:
            complete = False
            for error in errors:
                print("  " + shown(error))
        elif not paths:
            print("  No reported changes in scope")
    print(f"  Scanned {visited} worktree(s)")
    return complete


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=".", help="checkout to inspect (default: current directory)")
    parser.add_argument("--base", default="origin/main", help="local comparison ref (default: origin/main)")
    parser.add_argument("--path", default="", type=path_filter, metavar="PREFIX",
                        help="show only this primary repo path and its descendants")
    parser.add_argument("--peer", help="second local clone with corresponding files")
    parser.add_argument("--peer-base", help="peer comparison ref (default: origin/main)")
    parser.add_argument("--map", action="append", type=mapping, default=[], metavar="PEER_PREFIX=HERE_PREFIX",
                        help="translate peer paths into primary repo paths; repeat for disjoint prefixes")
    args = parser.parse_args()
    if bool(args.peer) != bool(args.map) or (args.peer_base and not args.peer):
        parser.error("use --peer with at least one --map (and optionally --peer-base)")
    for side in zip(*args.map):
        for index, prefix in enumerate(side):
            if any(suffix(prefix, other) is not None or suffix(other, prefix) is not None
                   for other in side[:index]):
                parser.error("mapped prefixes must be disjoint on each side")
    projects = [(args.repo, args.base, [(args.path, args.path)], "Primary")]
    if args.peer:
        peer_maps = scoped_maps(args.map, args.path)
        print("Peer changes are shown in primary-repository paths.")
        for source, target in peer_maps:
            print(f"  {shown(source or '.')} -> {shown(target or '.')}")
        projects.append((args.peer, args.peer_base or "origin/main", peer_maps, "Peer"))

    owners = defaultdict(list)
    complete = True
    seen = set()
    for repo, ref, maps, group in projects:
        try:
            common = git(repo, "rev-parse", "--path-format=absolute", "--git-common-dir")
            identity = Path(os.fsdecode(common).removesuffix("\n")).resolve()
            if identity in seen:
                parser.error("--peer belongs to the primary clone; its worktrees are already included")
            seen.add(identity)
            if not inspect(repo, ref, maps, group, bool(args.path or args.peer), owners):
                complete = False
        except (OSError, ValueError) as exc:
            print(f"{group} unavailable: {shown(str(exc))}")
            complete = False

    print("\nOverlapping paths")
    overlaps = sorted(path for path, locations in owners.items() if len(locations) > 1)
    for path in overlaps:
        print("  " + shown(path))
        for label in owners[path]:
            print("    " + label)
    if not overlaps:
        print("  None among the inspected changes")
    if not complete:
        print("Coverage incomplete. See the repository and worktree messages above.")
    return int(not complete)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as error:
        sys.exit(shown(str(error)))

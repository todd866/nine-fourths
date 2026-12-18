#!/usr/bin/env python3
"""Check syntactic identity between verbatim premise definitions in OmegaBridge/Discharge.lean
and their authoritative declarations in lean/mathlib/.

Why this exists: openai/math pins Lean v4.34.1 (fixedToolchain := true), whereas
lean/mathlib targets Lean v4.36.0 (direct import fails at Whole/ZeitlinSide.lean:144).
Every restated premise/interface declaration in OmegaBridge/Discharge.lean is verified
here to be token-for-token identical (modulo comments, whitespace, and module prefixes
stripped when restating inside OmegaBridge.Discharge) to its source in lean/mathlib/.
"""
from __future__ import annotations

from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
DISCHARGE = HERE / "OmegaBridge" / "Discharge.lean"
MATHLIB = HERE.parent / "mathlib"

# (bridge_decl_name, mathlib_rel_path, mathlib_decl_name)
SYNC_TARGETS: list[tuple[str, str, str]] = [
    ("Square", "Whole/ZeitlinSide.lean", "Square"),
    ("matMul", "Whole/ZeitlinHardness.lean", "matMul"),
    ("Separated", "Whole/ZeitlinHardness.lean", "Separated"),
    ("separatedRank", "Whole/ZeitlinHardness.lean", "separatedRank"),
    ("RecordRestriction", "Whole/RecordRank.lean", "RecordRestriction"),
    ("channelProduct", "Whole/RecordRank.lean", "channelProduct"),
    ("recordMat", "Whole/RecordRank.lean", "recordMat"),
    ("recordMatMul", "Whole/RecordRank.lean", "recordMatMul"),
    ("recordMatrixRank", "Whole/RecordRank.lean", "recordMatrixRank"),
    ("ExternalOmegaNineFourths", "Unification/RootNineFourths.lean", "ExternalOmegaNineFourths"),
    ("ExternalOmegaNineFourths.of_unit", "Unification/RootNineFourths.lean", "ExternalOmegaNineFourths.of_unit"),
    ("Record", "Unification/Registration.lean", "Record"),
    ("Registrar", "Unification/Registration.lean", "Registrar"),
    ("Registrar.recordHeat", "Unification/Registration.lean", "recordHeat"),
    ("PhysicalConstants", "Unification/BlackHole.lean", "PhysicalConstants"),
    ("massEnergy", "Unification/BlackHole.lean", "massEnergy"),
    ("hawkingTemp", "Unification/BlackHole.lean", "hawkingTemp"),
    ("bhEntropy", "Unification/BlackHole.lean", "bhEntropy"),
    ("bhBits", "Unification/BlackHole.lean", "bhBits"),
    ("KolmogorovScaling", "Unification/Turbulence.lean", "KolmogorovScaling"),
    ("KolmogorovScaling.recordCells", "Unification/Turbulence.lean", "KolmogorovScaling.recordCells"),
    ("BilinearAlg", "Unification/RootNineFourths.lean", "BilinearAlg"),
    ("LinearContains", "Unification/RootNineFourths.lean", "LinearContains"),
    ("LinearContainsMatMul", "Unification/RootNineFourths.lean", "LinearContainsMatMul"),
    ("PremiseP", "Unification/RootNineFourths.lean", "PremiseP"),
    ("ModeDictionary", "Unification/RootNineFourths.lean", "ModeDictionary"),
    ("ModeDictionary.ceilPower", "Unification/RootNineFourths.lean", "ModeDictionary.ceilPower"),
    ("commutatorNaiveAlg", "Unification/RootNineFourths.lean", "commutatorNaiveAlg"),
]

# Top-level declaration starters at column 0 (after stripping comments).
DECL_START = re.compile(
    r"^(?:(?:noncomputable|private|protected|public)\s+)*"
    r"(?:structure|def|abbrev|theorem|lemma|section|end|namespace|variable|open|#print)\b"
)

# Namespace prefixes that exist in lean/mathlib but are flat inside OmegaBridge.Discharge.
STRIP_PREFIXES = (
    "Whole.",
    "Registration.",
    "Unification.Registration.",
    "BlackHole.",
    "Unification.BlackHole.",
    "Turbulence.",
    "Unification.Turbulence.",
    "RootNineFourths.",
    "Unification.RootNineFourths.",
)


def strip_comments(source: str) -> str:
    """Remove Lean block comments (nested /- ... -/) and line comments (-- ...)."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and source[i] == '"':
            in_str = True
            out.append(source[i])
            i += 1
        elif in_str:
            out.append(source[i])
            if source[i] == "\\" and i + 1 < n:
                out.append(source[i + 1])
                i += 2
            else:
                if source[i] == '"':
                    in_str = False
                i += 1
        elif source[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and source[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth > 0:
            if source[i] == "\n":
                out.append("\n")
            i += 1
        elif source[i : i + 2] == "--":
            while i < n and source[i] != "\n":
                i += 1
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def extract_decl(source: str, decl_name: str) -> str:
    """Extract a single top-level declaration block by exact name."""
    cleaned = strip_comments(source)
    lines = cleaned.splitlines()
    pat = re.compile(
        rf"^(?:(?:noncomputable|private|protected|public)\s+)*"
        rf"(?:structure|def|abbrev)\s+{re.escape(decl_name)}(?=\s|\(|\[|\{{|:|$)"
    )
    start = None
    for idx, line in enumerate(lines):
        if pat.match(line):
            start = idx
            break
    if start is None:
        raise KeyError(f"Declaration {decl_name!r} not found")
    end = start + 1
    while end < len(lines):
        if lines[end] and not lines[end][0].isspace() and DECL_START.match(lines[end]):
            break
        end += 1
    return "\n".join(lines[start:end]).strip()


def normalize(decl_text: str, rename_from: str | None = None, rename_to: str | None = None) -> str:
    """Normalize whitespace, module prefixes, and optional namespace-scoped header name."""
    text = decl_text
    if rename_from and rename_to and rename_from != rename_to:
        text = re.sub(
            rf"^((?:(?:noncomputable|private|protected|public)\s+)*(?:structure|def|abbrev)\s+){re.escape(rename_from)}\b",
            rf"\1{rename_to}",
            text,
            count=1,
        )
    # Remove explicit `{Cell : Type*}` when it is bound by `variable {Cell : Type*}` in source.
    text = text.replace("{Cell : Type*} ", "")
    for prefix in STRIP_PREFIXES:
        text = text.replace(prefix, "")
    # Canonicalize whitespace around operators/punctuation.
    tokens = re.findall(r":=|->|→|↔|≤|≥|≠|∀|∃|∑|∏|⟨|⟩|⌈|⌉₊|[A-Za-z0-9_'.₀₁₂₃₄₅₆₇₈₉]+|\S", text)
    return " ".join(tokens)


def main() -> int:
    discharge_src = DISCHARGE.read_text(encoding="utf-8")
    failures: list[str] = []
    for bridge_name, rel_path, mathlib_name in SYNC_TARGETS:
        mathlib_path = MATHLIB / rel_path
        if not mathlib_path.is_file():
            failures.append(f"MISSING FILE: {mathlib_path}")
            continue
        try:
            b_raw = extract_decl(discharge_src, bridge_name)
        except KeyError as exc:
            failures.append(f"BRIDGE {exc}")
            continue
        try:
            m_raw = extract_decl(mathlib_path.read_text(encoding="utf-8"), mathlib_name)
        except KeyError as exc:
            failures.append(f"MATHLIB {rel_path}: {exc}")
            continue
        b_norm = normalize(b_raw, bridge_name, mathlib_name)
        m_norm = normalize(m_raw)
        if b_norm != m_norm:
            failures.append(
                f"MISMATCH {bridge_name} vs {rel_path}:{mathlib_name}\n"
                f"  bridge : {b_norm}\n"
                f"  mathlib: {m_norm}"
            )
    if failures:
        for msg in failures:
            print(msg, file=sys.stderr)
        return 1
    print(f"OK: {len(SYNC_TARGETS)}/{len(SYNC_TARGETS)} restated declarations in OmegaBridge/Discharge.lean are syntactically identical to lean/mathlib/")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

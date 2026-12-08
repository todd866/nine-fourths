#!/usr/bin/env python3
"""Residue audit tool (the subtraction method) for nine-fourths.

Extracts irreducible structure-field hypotheses and live Lean `#print axioms`
foundational dependencies (`propext`, `Classical.choice`, `Quot.sound`) across:
  - each Rival ontology (`lean/mathlib/Unification/Rivals/*.lean`),
  - Nine-Fourths `Premises.lean` and its core spine (`Landauer`, `Registration`,
    `Coherence`, `Turbulence`, `RecordPrice`),
  - Multicellular (`lean/mathlib/Unification/Multicellular/*.lean`), and
  - Upstream (`lean/mathlib/Unification/Upstream/*.lean`),

and generates (or checks) `docs/RESIDUE.md`.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import subprocess
import sys

TOOLS_DIR = Path(__file__).resolve().parent
REPO_ROOT = TOOLS_DIR.parent
MATHLIB_DIR = REPO_ROOT / "lean" / "mathlib"
DEFAULT_OUTPUT = REPO_ROOT / "docs" / "RESIDUE.md"

ALLOWED_FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}

NAME = r"[\w.']+"
THEOREM_DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|local)[ \t]+)*"
    rf"(?:theorem|lemma)\s+({NAME})"
)
PRIVATE_THEOREM_DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*private[ \t]+(?:(?:noncomputable|local)[ \t]+)*(?:theorem|lemma)\b"
)
SCOPE_RE = re.compile(
    rf"^(namespace|(?:(?:public|noncomputable|meta) )*section|end)"
    rf"(?:[ \t]+({NAME}))?[ \t]*$"
)
STRUCT_START = re.compile(
    rf"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable)[ \t]+)*"
    rf"(?:structure|class)\s+({NAME})(.*)$"
)
AUDIT_RESULT = re.compile(
    rf"^'({NAME})'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.M,
)
TOKENS = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
DELIMITERS = re.compile(r"/-|-/")

PROP_TYPE_HINTS = (
    "Prop",
    "≤",
    "≥",
    "<",
    ">",
    "=",
    "≠",
    "∀",
    "∃",
    "¬",
    "∧",
    "∨",
    "↔",
    "Monotone",
    "StrictMono",
    "Injective",
    "Surjective",
    "Bijective",
    "Continuous",
    "Tendsto",
    "REPred",
    "Computable",
    "Consistent",
    "Complete",
    "IsEmpty",
    "Nonempty",
    "Disjoint",
    "Mem",
    "∈",
    "⊆",
    "IsUnitary",
    "IsHermitian",
    "PosSemidef",
    "SatisfiesPoincare",
    "ResistsFlattening",
    "StrictlyExtends",
    "Extends",
)


@dataclass(frozen=True)
class FieldInfo:
    name: str
    type_expr: str
    is_prop: bool


@dataclass(frozen=True)
class StructureInfo:
    module: str
    full_name: str
    extends: str
    fields: tuple[FieldInfo, ...]


@dataclass(frozen=True)
class TheoremAxioms:
    module: str
    full_name: str
    foundations: frozenset[str]

    @property
    def choice_free(self) -> bool:
        return "Classical.choice" not in self.foundations

    @property
    def pure_kernel(self) -> bool:
        return len(self.foundations) == 0


@dataclass(frozen=True)
class OntologySpec:
    key: str
    label: str
    category: str
    modules: tuple[str, ...]
    unique_commitments: tuple[str, ...]


ONTOLOGIES: tuple[OntologySpec, ...] = (
    OntologySpec(
        key="nine_fourths_premises",
        label="Nine-Fourths (`Premises`)",
        category="Nine-Fourths",
        modules=("Unification.Premises",),
        unique_commitments=(
            "Finite interior carrier with tolerance partition on shadow (`Carrier`)",
            "Uniform history ensembles + second-law encoding heat (`EncodingProcess`)",
            "Embedded Zeitlin matrix-commutator restriction (`H1_zeitlin`)",
            "Equal-heat multi-continuation selection underdetermination (`FW.Choice`)",
        ),
    ),
    OntologySpec(
        key="nine_fourths_spine",
        label="Nine-Fourths Core Spine (`Landauer`, `Registration`, `Coherence`, `Turbulence`, `RecordPrice`)",
        category="Nine-Fourths",
        modules=(
            "Unification.Landauer",
            "Unification.Registration",
            "Unification.Coherence",
            "Unification.Turbulence",
            "Unification.RecordPrice",
        ),
        unique_commitments=(
            "Clausius second law (`ThermodynamicProcess.second_law`) + thermal bath `kT > 0`",
            "Fixed finite reusable memory + uniform cell-reset identification (`FiniteRegistrarRun.UniformCellReset`)",
            "Sustaining free-energy flow model (`Coherence.FlowModel`) vs zero-erasure interior coherence",
            "Kolmogorov K41 `L/η = Re^(3/4)` scaling + viscous clock `Re = dynamicRate / syncRate`",
            "Nonvanishing triangle obstruction (`Whole.separatingTest ≠ 0`) + `ω = 9/4` scaling hypothesis",
        ),
    ),
    OntologySpec(
        key="rival_hilbert",
        label="Rival 1: Hilbert-Space Fundamentalism",
        category="Rival",
        modules=("Unification.Rivals.HilbertFundamentalism",),
        unique_commitments=(
            "Primitive finite-dimensional Hilbert space + unit state vector (`MadDogSystem`)",
            "Preferred local tensor factorisation selected by Hamiltonian spectrum (`SpectralLocalityHypothesis`)",
            "Mutual-information distance ansatz `d = -L log(I/I₀)` (`CCMMetricModel`)",
        ),
    ),
    OntologySpec(
        key="rival_wfr",
        label="Rival 2: Wave-Function Realism",
        category="Rival",
        modules=("Unification.Rivals.WaveFunctionRealism",),
        unique_commitments=(
            "Fundamental `3N`-dimensional configuration space field `ψ : ℝ^(3N) → ℂ` (`WaveFunctionField`)",
            "Hamiltonian grouping of `3N` coordinates into `N` 3D Euclidean triples (`HamiltonianGrouping`)",
        ),
    ),
    OntologySpec(
        key="rival_bohm",
        label="Rival 3: Bohm Implicate Order",
        category="Rival",
        modules=("Unification.Rivals.BohmImplicateOrder",),
        unique_commitments=(
            "Reversible holomovement + explicate unfolding projection (`ImplicateOrder`)",
            "Configuration-space guidance velocity field (`PilotWaveGuidance`)",
        ),
    ),
    OntologySpec(
        key="rival_entanglement",
        label="Rival 4: Entanglement = Spacetime (Holography / ER=EPR)",
        category="Rival",
        modules=("Unification.Rivals.EntanglementSpacetime",),
        unique_commitments=(
            "Boundary bipartite quantum state with Ryu–Takayanagi area-entropy proportionality (`HolographicBipartiteModel`)",
        ),
    ),
    OntologySpec(
        key="rival_causal_sets",
        label="Rival 5: Causal Set Theory",
        category="Rival",
        modules=("Unification.Rivals.CausalSetTheory",),
        unique_commitments=(
            "Primitive locally finite discrete causal partial order (`CausalSet`: irreflexive, transitive, finite Alexandrov intervals)",
        ),
    ),
    OntologySpec(
        key="rival_constructor",
        label="Rival 6: Constructor Theory",
        category="Rival",
        modules=("Unification.Rivals.ConstructorTheory",),
        unique_commitments=(
            "Primitive counterfactual possible/impossible task predicate on substrates (`ConstructorSystem`)",
            "Superinformation media with incompatible copiable attribute sets (`SuperinformationMedium`)",
        ),
    ),
    OntologySpec(
        key="rival_wolfram_tegmark",
        label="Rival 7: Wolfram Hypergraphs & Tegmark MUH",
        category="Rival",
        modules=("Unification.Rivals.WolframAndTegmark",),
        unique_commitments=(
            "Local multiway rewrite relation with Church–Rosser causal invariance (`RewriteSystem`)",
            "Universal ensemble of all abstract mathematical structures up to isomorphism (`MathStructure`, `StructIso`)",
        ),
    ),
    OntologySpec(
        key="rival_amplituhedron",
        label="Rival 8: Amplituhedron / Positive Geometry",
        category="Rival",
        modules=("Unification.Rivals.Amplituhedron",),
        unique_commitments=(
            "On-shell positive semi-algebraic geometry with logarithmic canonical form (`PositiveInterval`, `PositiveGeometryModel`)",
        ),
    ),
    OntologySpec(
        key="rival_downstream",
        label="Rival 9: Kaluza–Klein & Calabi–Yau Compactifications",
        category="Rival",
        modules=("Unification.Rivals.DownstreamUnifications",),
        unique_commitments=(
            "Primitive background Lorentzian spacetime `M₄ × Kᵣ` with compact internal manifold (`CompactifiedSpacetime`)",
        ),
    ),
    OntologySpec(
        key="rivals_scoreboard",
        label="Rivals Comparison Infrastructure (`Interface`, `Compare`)",
        category="Rival Infrastructure",
        modules=("Unification.Rivals.Interface", "Unification.Rivals.Compare"),
        unique_commitments=(
            "Five-axis ontology profile and kernel-certified verdict wrapper (`OntologyProfile`, `CertifiedVerdict`, `RivalScoreRow`)",
        ),
    ),
    OntologySpec(
        key="multicellular",
        label="Multicellular Complexity & Surveillance (`Multicellular.*`)",
        category="Multicellular",
        modules=(
            "Unification.Multicellular.ComplexityProfile",
            "Unification.Multicellular.Contract",
            "Unification.Multicellular.Surveillance",
            "Unification.Multicellular.Ageing",
            "Unification.Multicellular.HonestLimit",
        ),
        unique_commitments=(
            "Injective whole evaluation vs finite-precision readout (`OpaqueWhole`, `ComputableComplexityMeasure`)",
            "Cooperation/cheating fitness-transfer payoff structure (`MulticellularPayoff`, `BindingDimensionCert`, `ImmuneTargetState`)",
            "Proofreading / probing compression scheme (`CompressionScheme`) and two-layer surveillance (`TwoLayerSurveillance`)",
            "Multiscale complexity decline + buffered marker lag (`OrganismState`, `SynapseAgeingState`)",
        ),
    ),
    OntologySpec(
        key="upstream",
        label="Upstream Limits (`Upstream.*`)",
        category="Upstream",
        modules=(
            "Unification.Upstream.Ghosts",
            "Unification.Upstream.Extender",
            "Unification.Upstream.Residue",
            "Unification.Upstream.TurbulenceEfficiency",
        ),
        unique_commitments=(
            "Poincaré flattening resistance (`ResistsFlattening`) + bi-Lipschitz flattenable tracker (`FlattensInto`) over `OpenAI94.HadamardSpaceData`",
            "Effective arithmetical language + r.e. Hilbert formal system + optional Gödel–Rosser interface (`ArithLanguage`, `FormalSystem`, `GodelRosserHypothesis`, `Extender`)",
            "Tarski closure-operator base system (`BaseSystem`, `FoundationalUsage`)",
            "Abstract computing-vs-coupling cost functions (`CostAsymmetrySchema`, `PowerLawCostAsymmetry`)",
        ),
    ),
)


def without_comments(source: str) -> str:
    """Replace Lean comments and string literals with spaces, preserving newlines."""
    parts: list[str] = []
    end = 0
    while match := TOKENS.search(source, end):
        parts.append(source[end:match.start()])
        end = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                marker = DELIMITERS.search(source, end)
                if marker is None:
                    end = len(source)
                    break
                end = marker.end()
                depth += 1 if marker[0] == "/-" else -1
            parts.append(re.sub(r"[^\n]", " ", source[match.start():end]))
        else:
            parts.append(re.sub(r"[^\n]", " ", match[0]))
    return "".join(parts) + source[end:]


def module_to_path(module: str) -> Path:
    return MATHLIB_DIR / (module.replace(".", "/") + ".lean")


def classify_field_is_prop(field_name: str, type_expr: str) -> bool:
    """Heuristic classification distinguishing propositional hypothesis fields from data fields."""
    t = " ".join(type_expr.split())
    if any(hint in t for hint in PROP_TYPE_HINTS):
        return True
    if field_name.startswith(("h", "is", "has", "no_", "not_", "all_", "closed_")):
        if ":" not in t and "→" not in t and t in {"ℝ", "ℕ", "ℤ", "ℚ", "Bool", "String"}:
            return False
        if any(op in t for op in ("<", "≤", "=", "≠", "∀", "∃", "→", "Prop")):
            return True
    return False


def parse_module_theorems(module: str, source: str) -> list[str]:
    """Return full names of all non-private theorem/lemma declarations in `source`."""
    stripped = without_comments(source)
    scopes: list[str | None] = []
    names: list[str] = []
    pending_attrs = ""
    for line in stripped.splitlines():
        if line.lstrip().startswith("@[") and line.rstrip().endswith("]"):
            pending_attrs += line + " "
            continue
        full_line = pending_attrs + line
        pending_attrs = ""
        if scope := SCOPE_RE.fullmatch(line.strip()):
            kind, name = scope.groups()
            if kind == "end":
                if scopes:
                    scopes.pop()
            else:
                scopes.append(name if kind == "namespace" else None)
        elif match := THEOREM_DECL.match(full_line):
            if PRIVATE_THEOREM_DECL.match(full_line):
                continue
            name = match[1]
            if name.startswith("_root_."):
                names.append(name.removeprefix("_root_."))
            else:
                names.append(".".join([s for s in scopes if s] + [name]))
    return names


def parse_module_structures(module: str, source: str) -> list[StructureInfo]:
    """Extract `structure`/`class` declarations and their fields from a Lean file."""
    stripped = without_comments(source)
    lines = stripped.splitlines()
    scopes: list[str | None] = []
    results: list[StructureInfo] = []
    i = 0
    n = len(lines)

    while i < n:
        line = lines[i]
        if scope := SCOPE_RE.fullmatch(line.strip()):
            kind, name = scope.groups()
            if kind == "end":
                if scopes:
                    scopes.pop()
            else:
                scopes.append(name if kind == "namespace" else None)
            i += 1
            continue

        m = STRUCT_START.match(line)
        if not m:
            i += 1
            continue

        base_indent = len(line) - len(line.lstrip(" "))
        struct_name = m.group(1)
        header_lines = [m.group(2)]
        j = i + 1
        while j < n and "where" not in " ".join(header_lines).split():
            nxt = lines[j]
            if nxt.strip() == "":
                break
            nxt_indent = len(nxt) - len(nxt.lstrip(" "))
            if nxt_indent <= base_indent and not nxt.strip().startswith("where"):
                break
            header_lines.append(nxt.strip())
            j += 1
            if "where" in nxt.split():
                break

        header_text = " ".join(header_lines)
        extends_match = re.search(r"\bextends\s+(.*?)(?:\bwhere\b|$)", header_text)
        extends_str = extends_match.group(1).strip() if extends_match else ""

        # Collect indented body lines belonging to the structure.
        body_lines: list[tuple[int, str]] = []
        if "where" in header_text.split():
            while j < n:
                raw = lines[j]
                s = raw.strip()
                if s == "":
                    j += 1
                    continue
                ind = len(raw) - len(raw.lstrip(" "))
                if ind <= base_indent:
                    break
                if s.startswith("deriving "):
                    j += 1
                    continue
                body_lines.append((ind, s))
                j += 1

        # Group body lines into fields (starting at minimum body indent).
        fields: list[FieldInfo] = []
        if body_lines:
            field_indent = min(ind for ind, _ in body_lines)
            cur_chunks: list[str] = []
            for ind, s in body_lines:
                if ind == field_indent and cur_chunks:
                    entry = " ".join(cur_chunks)
                    _append_parsed_field(fields, entry)
                    cur_chunks = [s]
                else:
                    cur_chunks.append(s)
            if cur_chunks:
                _append_parsed_field(fields, " ".join(cur_chunks))

        full_name = ".".join([s for s in scopes if s] + [struct_name])
        results.append(
            StructureInfo(
                module=module,
                full_name=full_name,
                extends=extends_str,
                fields=tuple(fields),
            )
        )
        i = j

    return results


def _append_parsed_field(fields: list[FieldInfo], entry: str) -> None:
    entry = entry.strip()
    if not entry:
        return
    # Skip default-value-only or instance-binder lines like `[finVert : Fintype Vert]` cleanly.
    if entry.startswith("[") and entry.endswith("]"):
        inner = entry[1:-1].strip()
        if ":" in inner:
            fname, ftype = inner.split(":", 1)
            fields.append(FieldInfo(fname.strip(), ftype.strip(), False))
        return
    if entry.startswith("(") and entry.endswith(")"):
        inner = entry[1:-1].strip()
        if ":" in inner:
            fname, ftype = inner.split(":", 1)
            for part in fname.split():
                fields.append(FieldInfo(part.strip(), ftype.strip(), classify_field_is_prop(part.strip(), ftype)))
        return
    # Match `name : type` (with optional `:= default` stripped).
    m = re.match(r"^([\w.' ]+?)\s*:\s*(.+)$", entry)
    if not m:
        return
    names_part = m.group(1).strip()
    type_part = re.split(r"\s*:=\s*", m.group(2), maxsplit=1)[0].strip()
    for part in names_part.split():
        fields.append(FieldInfo(part, type_part, classify_field_is_prop(part, type_part)))


def query_lean_axioms(modules: list[str], decls_by_module: dict[str, list[str]]) -> dict[str, frozenset[str]]:
    """Run a single `lake env lean --stdin` pass to fetch `#print axioms` for every theorem."""
    lines: list[str] = [f"import {m}" for m in modules]
    for m in modules:
        for decl in decls_by_module.get(m, []):
            lines.append(f"#print axioms {decl}")
    source = "\n".join(lines) + "\n"

    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=MATHLIB_DIR,
        input=source,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        env=env,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"lake env lean failed (rc={proc.returncode}):\n{proc.stdout}")

    found: dict[str, frozenset[str]] = {}
    for printed_name, deps in AUDIT_RESULT.findall(proc.stdout):
        dep_set = frozenset(d.strip() for d in deps.split(",") if d.strip())
        bad = dep_set - ALLOWED_FOUNDATIONS
        if bad:
            raise RuntimeError(f"Forbidden foundations in {printed_name}: {sorted(bad)}")
        found[printed_name] = dep_set
    return found


@dataclass
class OntologyAudit:
    spec: OntologySpec
    structures: list[StructureInfo] = field(default_factory=list)
    theorems: list[TheoremAxioms] = field(default_factory=list)

    @property
    def prop_field_count(self) -> int:
        return sum(sum(1 for f in s.fields if f.is_prop) for s in self.structures)

    @property
    def data_field_count(self) -> int:
        return sum(sum(1 for f in s.fields if not f.is_prop) for s in self.structures)

    @property
    def choice_free_count(self) -> int:
        return sum(1 for t in self.theorems if t.choice_free)

    @property
    def pure_kernel_count(self) -> int:
        return sum(1 for t in self.theorems if t.pure_kernel)

    @property
    def classical_count(self) -> int:
        return sum(1 for t in self.theorems if not t.choice_free)

    @property
    def union_foundations(self) -> frozenset[str]:
        acc: set[str] = set()
        for t in self.theorems:
            acc.update(t.foundations)
        return frozenset(acc)


def collect_audit(static_only: bool = False) -> list[OntologyAudit]:
    all_modules: list[str] = []
    decls_by_module: dict[str, list[str]] = {}
    structs_by_module: dict[str, list[StructureInfo]] = {}

    for spec in ONTOLOGIES:
        for m in spec.modules:
            if m in decls_by_module:
                continue
            path = module_to_path(m)
            if not path.exists():
                raise FileNotFoundError(f"Missing Lean module {m} at {path}")
            src = path.read_text(encoding="utf-8")
            all_modules.append(m)
            decls_by_module[m] = parse_module_theorems(m, src)
            structs_by_module[m] = parse_module_structures(m, src)

    axiom_map: dict[str, frozenset[str]] = {}
    if not static_only:
        axiom_map = query_lean_axioms(all_modules, decls_by_module)

    audits: list[OntologyAudit] = []
    for spec in ONTOLOGIES:
        oa = OntologyAudit(spec=spec)
        for m in spec.modules:
            oa.structures.extend(structs_by_module[m])
            for decl in decls_by_module[m]:
                deps = axiom_map.get(decl, frozenset())
                if not static_only and decl not in axiom_map:
                    raise RuntimeError(f"Missing #print axioms output for {decl} (module {m})")
                oa.theorems.append(TheoremAxioms(module=m, full_name=decl, foundations=deps))
        audits.append(oa)
    return audits


def format_foundations(fset: frozenset[str]) -> str:
    if not fset:
        return "*(none — pure kernel)*"
    order = ["propext", "Quot.sound", "Classical.choice"]
    ordered = [x for x in order if x in fset] + sorted(fset - set(order))
    return ", ".join(f"`{x}`" for x in ordered)


def render_markdown(audits: list[OntologyAudit]) -> str:
    total_structs = sum(len(a.structures) for a in audits)
    total_prop_fields = sum(a.prop_field_count for a in audits)
    total_data_fields = sum(a.data_field_count for a in audits)
    total_thms = sum(len(a.theorems) for a in audits)
    total_cf = sum(a.choice_free_count for a in audits)
    total_pure = sum(a.pure_kernel_count for a in audits)
    total_cl = sum(a.classical_count for a in audits)

    # Common foundations across all audited groups that have ≥1 theorem.
    nonempty_groups = [a for a in audits if a.theorems]
    common_foundations = (
        frozenset.intersection(*(a.union_foundations for a in nonempty_groups))
        if nonempty_groups
        else frozenset()
    )

    out: list[str] = [
        "<!-- Generated by tools/residue_audit.py. Do not edit by hand; run: python3 tools/residue_audit.py --update -->",
        "",
        "# Ontological Residue Audit (The Subtraction Method)",
        "",
        (
            "This report applies the **subtraction method** (`Unification.Upstream.Residue`) across "
            "the Nine-Fourths `Premises` and core spine, every formalised Rival ontology "
            "(`Unification/Rivals/`), `Unification/Multicellular/`, and `Unification/Upstream/`. "
            "Everything provable inside Lean 4 + Mathlib is stripped out; what remains visible is "
            "the **irreducible residue**:"
        ),
        "",
        "1. **Domain residue:** explicit `structure` / `class` fields encoding physical, biological, logical, or ontological commitments (no global postulates exist anywhere in this repository).",
        "2. **Foundational residue:** the exact subset of Lean's three standard foundations (`propext`, `Quot.sound`, `Classical.choice`) reported by the Lean kernel via `#print axioms` for every non-private theorem.",
        "",
        f"**Totals audited:** **{len(audits)}** theory groups, **{sum(len(a.spec.modules) for a in audits)}** Lean modules, **{total_structs}** hypothesis structures (**{total_data_fields}** carrier/data fields, **{total_prop_fields}** propositional constraint fields), and **{total_thms}** theorems (**{total_cf}** choice-free / constructive-invariant, of which **{total_pure}** use zero foundations; **{total_cl}** invoke `Classical.choice`).",
        "",
        "---",
        "",
        "## 1. Cross-Ontology Residue Table",
        "",
        "| Theory / Ontology | Modules | Structures | Data Fields | Prop Hypotheses | Theorems | Choice-Free (Constructive) | Uses `Classical.choice` | Foundations Used |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ]

    for a in audits:
        n_thms = len(a.theorems)
        pct = (100.0 * a.choice_free_count / n_thms) if n_thms else 0.0
        out.append(
            f"| {a.spec.label} | {len(a.spec.modules)} | {len(a.structures)} | "
            f"{a.data_field_count} | {a.prop_field_count} | {n_thms} | "
            f"{a.choice_free_count} ({pct:.0f}%) | {a.classical_count} | "
            f"{format_foundations(a.union_foundations)} |"
        )

    out.extend([
        "",
        "---",
        "",
        "## 2. Residue Common to All Ontologies",
        "",
        "### 2.1 Foundational residue common to every group",
        "",
        f"Intersection of Lean kernel foundations used across all {len(nonempty_groups)} audited theory groups: **{format_foundations(common_foundations)}**.",
        "",
        "- **Pure dependent type theory (CIC)** underlies every module (inductive types, universes, definitional equality, dependent functions).",
        "- **`propext` and `Quot.sound`** enter almost universally whenever Mathlib finite sets (`Finset`), real numbers (`ℝ`), or extensionality lemmas are used.",
        "- **`Classical.choice`** is **not** needed for pure finite combinatorics, poset order, rewriting, or Hilbert deduction, but enters systematically wherever Cauchy reals (`ℝ`), `Finset.exists_max_image`, non-constructive `Classical.choose`, or classical proof by contradiction (`by_contra` on undecidable predicates) appear.",
        "",
        "### 2.2 Structural residue common to every physical/ontological model",
        "",
        "Even before any domain law is added, every audited ontology presupposes at least three irreducible structural slots (cf. `Unification.Rivals.Interface.OntologyProfile`):",
        "",
        "1. **A carrier / arena type** (`Type*`): the primitive state space or substrate (`Ω`, `Vert`, `Sent`, `C`, `S`, `ι`, `Fin (3 * N)`).",
        "2. **A dynamical, relational, or structural law** on that carrier (evolution operator, rewrite relation, partial order, metric/Hadamard distance, or inference closure).",
        "3. **An observational or readout interface** mapping upstream states to comparable quantities (probabilities, distances, entropies, complexity readouts, provable sentences, or cost functions).",
        "",
        "---",
        "",
        "## 3. Residue Unique to Each Ontology",
        "",
        "By `Unification.Upstream.Residue.unique_pairwise_disjoint` and `common_disjoint_unique`, the commitments below distinguish each ontology from every other audited framework:",
        "",
    ])

    for a in audits:
        out.append(f"### {a.spec.label}")
        for item in a.spec.unique_commitments:
            out.append(f"- {item}")
        out.append("")

    out.extend([
        "---",
        "",
        "## 4. Base-System Relativity and Classical-vs-Constructive Invariance",
        "",
        "> **Caveat (`Unification.Upstream.Residue.BaseSystem.residue_relative_to_base`):**",
        "> Residue is **always relative to the chosen base system**. Strengthening the base logic "
        "(for example, moving from intuitionistic type theory to Lean 4 + `propext` + `Quot.sound` + `Classical.choice`, "
        "or adding external results like Kolmogorov's `Re^(9/4)` scaling or Gödel–Rosser) strictly shrinks the remaining "
        "irreducible residue (`stronger_base_drops_provable_hypothesis`). Conversely, weakening the base moves classical "
        "principles back into the residue. Lean strips out what follows *within Lean's kernel*; it does not define a "
        "base-independent 'essence'.",
        "",
        "### 4.1 Live `#print axioms` Choice-Free Audit (Per Module)",
        "",
        "Each row below records the live Lean kernel `#print axioms` output per non-private theorem (tabulated using the `Unification.Upstream.Residue.FoundationalUsage` bookkeeping schema). Theorems whose kernel dependency set omits `Classical.choice` do not rely on Lean's classical choice principle (using at most `propext` and `Quot.sound`, or zero extensions in the pure-kernel column).",
        "",
        "| Module | Theorems | Pure Kernel (0 foundations) | Choice-Free (Constructive-Invariant) | Uses `Classical.choice` | Primary `Classical.choice` Entry Point |",
        "| --- | ---: | ---: | ---: | ---: | --- |",
    ])

    seen_mods: set[str] = set()
    for a in audits:
        for m in a.spec.modules:
            if m in seen_mods:
                continue
            seen_mods.add(m)
            m_thms = [t for t in a.theorems if t.module == m]
            n_m = len(m_thms)
            n_pure = sum(1 for t in m_thms if t.pure_kernel)
            n_cf = sum(1 for t in m_thms if t.choice_free)
            n_cl = n_m - n_cf
            if n_cl == 0:
                entry = "*(none — 100% choice-free)*"
            elif m == "Unification.Upstream.Extender":
                entry = "`Partrec`/`Primcodable` (`REPred`), `Classical.choose` in `godelExtender` / `rosserExtender`, `by_contra` in `incompleteness_from_halting`"
            elif m == "Unification.Upstream.Residue":
                entry = "Classical `by_cases` in `stronger_base_drops_provable_hypothesis`, `Set.iInter`/`Set.iUnion` classical lattice lemmas"
            elif m == "Unification.Premises":
                entry = "`ℝ` / `Finset.exists_max_image` / `Classical.choice` in `idealEncoding`, `H2'.minimum`, `FW.not_which`"
            elif "Rivals" in m:
                entry = "`ℝ` / `ℂ` / Mathlib `Matrix` & `Finset` classical decidability"
            else:
                entry = "`ℝ` (Cauchy reals / `Real.log` / `Real.rpow` / `Real.sqrt`) or classical `Decidable`"
            out.append(f"| `{m}` | {n_m} | {n_pure} | {n_cf} | {n_cl} | {entry} |")

    out.extend([
        "",
        "### 4.2 Notable Constructive-Invariant Islands",
        "",
        "Across the audited library, the following core theorems are verified **choice-free** (zero `Classical.choice` in `#print axioms`) and therefore survive intact under constructive reasoning:",
        "",
    ])

    for a in audits:
        cf_names = [t.full_name for t in a.theorems if t.choice_free]
        if not cf_names:
            continue
        sample = cf_names[:8]
        more = f" (+{len(cf_names) - len(sample)} more)" if len(cf_names) > len(sample) else ""
        sample_str = ", ".join(f"`{name}`" for name in sample)
        out.append(f"- **{a.spec.label}** ({len(cf_names)}/{len(a.theorems)} choice-free): {sample_str}{more}")

    out.extend([
        "",
        "---",
        "",
        "## 5. Per-Ontology Irreducible Hypothesis Catalogue",
        "",
        "Every `structure` / `class` declared in each audited module, separated into carrier/data fields and propositional constraint fields:",
        "",
    ])

    for a in audits:
        out.append(f"### {a.spec.label}")
        out.append("")
        out.append(f"- **Modules:** " + ", ".join(f"`{m}`" for m in a.spec.modules))
        out.append(
            f"- **Foundational profile:** {len(a.theorems)} theorems "
            f"({a.choice_free_count} choice-free, {a.pure_kernel_count} pure-kernel, "
            f"{a.classical_count} classical); foundations = {format_foundations(a.union_foundations)}."
        )
        if not a.structures:
            out.append("- **Declared structures:** *(none — theorem-only / wrapper module)*")
            out.append("")
            continue
        out.append("")
        for s in a.structures:
            ext = f" (extends `{s.extends}`)" if s.extends else ""
            data_fs = [f for f in s.fields if not f.is_prop]
            prop_fs = [f for f in s.fields if f.is_prop]
            out.append(f"- **`{s.full_name}`**{ext} (`{s.module}`):")
            if data_fs:
                data_list = ", ".join(f"`{f.name}`" for f in data_fs)
                out.append(f"  - *Data/carrier fields ({len(data_fs)}):* {data_list}")
            if prop_fs:
                prop_list = ", ".join(f"`{f.name}`" for f in prop_fs)
                out.append(f"  - *Irreducible hypothesis fields ({len(prop_fs)}):* {prop_list}")
            if not data_fs and not prop_fs:
                out.append("  - *(no explicit fields)*")
        out.append("")

    return "\n".join(out).rstrip() + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_OUTPUT,
        help="Path to write/check Markdown report (default: docs/RESIDUE.md)",
    )
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Skip live `lake env lean` #print axioms query (structure extraction only).",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--update", action="store_true", help="Write/update docs/RESIDUE.md")
    mode.add_argument("--check", action="store_true", help="Exit non-zero if docs/RESIDUE.md is stale")
    mode.add_argument("--json", action="store_true", help="Print machine-readable JSON summary")
    args = parser.parse_args(argv)

    audits = collect_audit(static_only=args.static_only)

    if args.json:
        payload = [
            {
                "key": a.spec.key,
                "label": a.spec.label,
                "category": a.spec.category,
                "modules": list(a.spec.modules),
                "structures": len(a.structures),
                "data_fields": a.data_field_count,
                "prop_fields": a.prop_field_count,
                "theorems": len(a.theorems),
                "choice_free": a.choice_free_count,
                "pure_kernel": a.pure_kernel_count,
                "classical": a.classical_count,
                "foundations": sorted(a.union_foundations),
            }
            for a in audits
        ]
        print(json.dumps(payload, indent=2))
        return 0

    rendered = render_markdown(audits)

    if args.check:
        if not args.output.exists():
            print(f"{args.output} is missing. Run: python3 tools/residue_audit.py --update", file=sys.stderr)
            return 1
        current = args.output.read_text(encoding="utf-8")
        if current != rendered:
            print(f"{args.output} is stale. Run: python3 tools/residue_audit.py --update", file=sys.stderr)
            return 1
        print(f"OK: {args.output} is up to date ({sum(len(a.theorems) for a in audits)} theorems audited).")
        return 0

    if args.update:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
        print(
            f"Updated {args.output} ({len(rendered.splitlines())} lines, "
            f"{sum(len(a.theorems) for a in audits)} theorems audited)."
        )
        return 0

    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

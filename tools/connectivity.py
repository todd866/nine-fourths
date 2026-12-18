#!/usr/bin/env python3
"""Measure how connected the Lean library is by theorem use, and list the missing joins.

A join from module A to module B is a written declaration of A whose statement or proof
refers to a written declaration of B. Imports do not count. The edge list comes from
lean/mathlib/scripts/Connectivity.lean, run after `lake build Unification`:

    python3 tools/connectivity.py              # print the report
    python3 tools/connectivity.py --update     # rewrite docs/CONNECTIVITY.md
    python3 tools/connectivity.py --json OUT   # dump the raw numbers
    python3 tools/connectivity.py --edges F    # reuse an edge list instead of running Lean
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass, field
import datetime as dt
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean" / "mathlib"
DEFAULT_EDGES = LEAN_DIR / ".lake" / "connectivity" / "edges.tsv"
DOC = REPO_ROOT / "docs" / "CONNECTIVITY.md"

# Fields, by ordered patterns on the module name with the `Unification.` prefix removed.
# The first match wins. Unmatched modules fall back to keywords in their module docstring,
# then to "other". Edit this map when a module lands in the wrong field.
FIELDS = [
    ("foundations", "Spine, premises, rivals, cross-field interlocks"),
    ("time", "Time, clocks, registration counts"),
    ("thermo", "Thermodynamics, Landauer, records and their price"),
    ("fluids", "Fluids, Navier–Stokes, turbulence"),
    ("gravity", "Gravity, horizons, geometry, cosmology"),
    ("quantum", "Quantum, modular, measurement"),
    ("numbers", "Number theory, primes, zeta"),
    ("computation", "Computation, ω, codes, matrix multiplication"),
    ("biology", "Biology, neuro, agency"),
    ("statistics", "Statistics, concentration, mean dimension"),
    ("other", "Not matched by any rule"),
]
FIELD_NAMES = [name for name, _ in FIELDS]

NAME_RULES: list[tuple[str, str]] = [
    ("foundations", r"^(Spine|RegistrationSpine|PhysicsSpine|Chain$|Premises|Foundations|Interlock|"
                    r"CrossDomainInterlock|Hinge|Rivals|Upstream|Unification$|RootNineFourths|"
                    r"Correspondence|BitFromIt|ResidueAudit|SpaceTimeSplit|MeasuredSpacetime\b)"),
    ("biology", r"^(CellBio|Multicellular|Neuro|Metabolic|Signalling|ReceiverOnset|ReceiverOnset\.|"
                r"AgencyClause|Anthro|CodeSelection|SelectionGradient|DepositedFeedback|"
                r"StateFormation|Fold|Chain[A-Z]|Mode(Lock|Repertoire|Persistence)|PoolRegister|"
                r"EncounterLoop|Array|Jamming|Engine|SelfPrediction|Saturation|Coherence|"
                r"OrderParameter|Synchrony|Scale$|NestedPulse|MRIEcho|EchoRecord|LoopResonance|"
                r"Collective|RobustRegistration|SharedEvent|NearThreshold|CoherenceOnset|"
                r"CoherenceEdgeLaw|OnsetOrderLaw|WeakEntrainment|TwoOscillatorLock|"
                r"Alignment|SmallCauseLateEffect|ThresholdRecord|Alignment\.)"),
    ("time", r"^(RegistrationCore|RegistrationClock|RegistrationCount|Registration$|Registrar|"
             r"SteadyRegistrar|Simultaneity|Clocks?$|Clock|.*Clock|Metatime|CausalTime|Time|"
             r"ThermalTime|ModularTime|PhaseSlip|Tick|MarkovTick|EventCount|CycleClock|"
             r"PrimeTicks|CascadeTime|TimeLine|Winding|JointPeriod|ForwardHorizon|"
             r"StationaryWholeClock|ThermalRotorTick|MovingSurfaceArrow|PathDependentTime|"
             r"Anchors\.PathDependentTime|EmergentNavierStokes|LerayRegistration)"),
    ("numbers", r"^(Prime|Zeta|ZetaHorizon|Weil|Farey|Hurwitz|Theta|Moonshine|ThreeGap|Transcendence|"
                r"CombinationTones|SlowCombinations|MasonRecords|ShearSpectralZeta|ShearPrimeRecord|"
                r"PeriodicWaveComparison|TorusArithmetic|ReversibleRoots|CriticalClock|"
                r"PrimeRooted|PrimeTorus|NestedTorus|TensorStack|Bridges\.WeilLadderLoss)"),
    ("fluids", r"^(Turbulence|Triad|TriadRank|Galerkin|Leray|NavierStokes|Zeitlin|Whole\.Zeitlin|Shear|"
               r"Euler|AdvectedEuler|Kinetic|ExchangeDiffusion|Continuum|Cascade|K41|Whole\.K41|"
               r"Onsager|Helicity|Vortex|Blowup|HilbertHydrodynamics|ConvexIntegration|FourierBudget|"
               r"Torus|OscillatorNavierStokes|ReversibleHandover|S3|TernaryS3|PlanarNoStretching|"
               r"SpectralDefect|ShellTriads|Kolmogorov|DeffPhase|ForcedRecurrence|LowPassEnergy|"
               r"CasimirNoAnomaly|ClosureRigidity|KirillovFloor|SolenoidDensity|CenteredKernel|"
               r"MidpointUnroll|ConstraintSplitCascade|Bridges\.(TriadFourier|EulerSensor))"),
    ("gravity", r"^(Jacobson|Unruh|BlackHole|Cosmolog|CosmicWeb|Horizon|Curvature|Geometry|"
                r"CodeLayerGeometry|Spacetime|KerrNewman|Gravity|GravityRecord|PageCurve|"
                r"Evaporation|Anchors\.(AreaTheorem|InverseSquare)|PseudoRiemannian|AreaFromCut|"
                r"AreaCollision|WholeHyperbolic|WaveMemory|FlatLimit|ErasureIntoGeometry|"
                r"RenormalizationAsCut|VortexAreaLaw|StrongCouplingAreaLaw|LatticeGauge|"
                r"CodimTwo|LatticeLinking|CondensateSurface|Whole\.SelfUpdate)"),
    ("quantum", r"^(Quantum|QuantumClassical|Modular|Entanglement|MonogamyCHSH|TsirelsonBridge|"
                r"Anchors\.(Bell|Collisional|QuantumZeno)|Dephasing|Physlib|Measurement|Collapse|"
                r"Dequantization|GlobalMarkov|ComplexUnregistered|RecordRank|LoopsDetermine|"
                r"OrderFinding|BranchesAreCutRelative|BranchScale|SupportUncertainty|"
                r"MeasurementCentre|MeasurementAsErasure)"),
    ("thermo", r"^(Landauer|Anchors\.(Landauer|Szilard)|Write|Erasure|Gibbs|Thermal|Entropy|"
               r"Bridges\.Entropy|Bath|Bridges\.BathShadow|Dissipation|Restoring|Record|Whole\.Record|"
               r"Ledger|Price|BitPrice|Budget|MechanismBudgets|Szilard|Stosszahl|Reset|ResetFrom|"
               r"Heat|Resistance|Tripod|WholeImpedance|AnnularVoltage|MixingEntropy|"
               r"FeedbackBound|ShadowLeak|BathLeak|CertaintyFront|OneBitRecord|CubeRecord|"
               r"NotFiniteRecord|ThresholdFromLandauer|HorizonLimit|ReversibleSurvival|"
               r"RecordRequiresErasure|CodesFromCollisions|EntropyCertificate|"
               r"RegistrationAssistedTransport|StorageVsDynamics|PolyaReturns|Polya$)"),
    ("computation", r"^(Omega|OmegaNetworks|OmegaBridge|OmegaMoves|OmegaUpper|OmegaLower|OpenAI94|Code|"
                    r"PhysicalMatMul|MatMul|Mesh|MeshBridge|Complexity|ComplexityEngine|Rewriting|"
                    r"Tensor|BoxForm|BoxVsSphere|Bracket|MixtureKraft|BlockSampling|Whole\.(BlockMul|"
                    r"CutsVsWhole|SeparatingTest|Objections)|Channel|ColouredCover|ColourRefinement|"
                    r"CutTower|CutAveraged|CutProject|GaussianEngine|QuadraticMinimal|DescentCodeCost|"
                    r"Vendor|ShadowClosure|ShadowFold|ShadowTails|Interlock|CancellationMeet|"
                    r"InfiniteWhole|GraphConsensus|SectorJoin)"),
    ("statistics", r"^(StatAudit|Markov|Cube|ProductMcDiarmid|Hoeffding|Concentration|Hypercontractive|"
                   r"Surprisal|Estimate|DimensionEstimate|Sampling|MeanDimension|EffectiveDimension|"
                   r"CountableF|FibrePartition|EquicontinuousFactor|EquicontinuousRate|RateBound|"
                   r"RateDimension|ObservationWindow|OrderRefinement|FactorWindow|Lyapunov|"
                   r"JitterCapacity|Saturation|MeanDimensionBridge|RecordMultiplicity|"
                   r"OrbitStability|RecordAnomaly|AnisotropicRecord|DetectorReference)"),
]
# Modules the programme's spine runs through; the reachability matrix is drawn between them.
KEY_MODULES = [
    "RegistrationCore", "TimeFromReversibleWhole", "CausalTime", "Metatime", "ThermalTime",
    "ModularTime", "Landauer", "GibbsClausius", "EmergentNavierStokes", "LerayRegistration",
    "NavierStokesSubstrate", "BlowupHandover", "OscillatorNavierStokes.ReversibleHandover",
    "Turbulence", "CancellationMeet", "Jacobson", "BlackHole", "QuantumClassical",
    "QuantumClassicalCrossover", "Primes", "PrimeOrbitStates", "PrimeBathArrow", "OmegaBridge",
    "Chain", "Spine",
]
FEW = 10  # a field pair with at most this many joined module pairs is on the to-do list

COMPILED_RULES = [(f, re.compile(p)) for f, p in NAME_RULES]

# Modules the patterns would misplace, by module name without the `Unification.` prefix.
OVERRIDES = {
    "LockClosure": "time",
    "Bridges.GaussianThetaTrace": "numbers",
    "Bridges.ThetaHistoryKernel": "numbers",
    "Bridges.EvaporationLifetime": "gravity",
}

DOC_KEYWORDS = {
    "time": ["clock", "tick", "registered time", "time"],
    "thermo": ["landauer", "entropy", "heat", "erasure", "thermodynamic"],
    "fluids": ["navier", "turbulen", "viscos", "vortic", "euler", "fluid"],
    "gravity": ["horizon", "gravity", "curvature", "metric", "cosmolog", "black hole"],
    "quantum": ["quantum", "hilbert", "density matrix", "unitary", "chsh"],
    "numbers": ["prime", "zeta", "riemann", "arithmetic"],
    "computation": ["matrix multiplication", "omega", "ω", "tensor rank", "code", "algorithm"],
    "biology": ["neuron", "cell", "biolog", "organism", "brain", "assembly"],
    "statistics": ["probability", "concentration", "variance", "markov", "estimat"],
}


def module_field(module: str, doc: str) -> tuple[str, str]:
    """Field of a module, and how it was assigned ("name", "doc" or "none")."""
    short = module.removeprefix("Unification.")
    if module.startswith("Whole.") and not short.startswith("Whole."):
        short = module
    if short in OVERRIDES:
        return OVERRIDES[short], "name"
    for name, rule in COMPILED_RULES:
        if rule.match(short):
            return name, "name"
    text = doc.lower()
    scores = {f: sum(text.count(k) for k in keys) for f, keys in DOC_KEYWORDS.items()}
    best = max(scores, key=scores.get)
    if scores[best] > 0:
        return best, "doc"
    return "other", "none"


def module_doc(module: str) -> str:
    """First module docstring of a module's source file, or ''."""
    path = LEAN_DIR / (module.replace(".", "/") + ".lean")
    try:
        text = path.read_text(encoding="utf-8")
    except OSError:
        return ""
    match = re.search(r"/-!(.*?)-/", text, re.S)
    return match[1] if match else ""


@dataclass
class Graph:
    modules: list[str]
    imports: dict[str, set[str]]
    decls: dict[str, list[tuple[str, str]]]  # module -> [(decl, kind)]
    # (srcModule, srcDecl, tgtModule, tgtDecl, inStatement)
    uses: list[tuple[str, str, str, str, bool]]
    fields: dict[str, str] = field(default_factory=dict)
    field_source: dict[str, str] = field(default_factory=dict)


def run_lean(out: Path) -> None:
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lake", "env", "lean", "--run", "scripts/Connectivity.lean", str(out)]
    if shutil.which("heavy-slot"):
        cmd = ["heavy-slot", "--", *cmd]
    print("running:", " ".join(cmd), file=sys.stderr)
    subprocess.run(cmd, cwd=LEAN_DIR, check=True)


def read_edges(path: Path) -> Graph:
    modules, imports, decls, uses = [], defaultdict(set), defaultdict(list), []
    for line in path.read_text(encoding="utf-8").splitlines():
        row = line.split("\t")
        if row[0] == "M":
            modules.append(row[1])
        elif row[0] == "I":
            imports[row[1]].add(row[2])
        elif row[0] == "D":
            decls[row[1]].append((row[2], row[3]))
        elif row[0] == "U":
            uses.append((row[1], row[2], row[3], row[4], row[5] == "T"))
    g = Graph(sorted(modules), imports, decls, uses)
    for m in g.modules:
        g.fields[m], g.field_source[m] = module_field(m, module_doc(m))
    return g


def components(nodes: list[str], edges: set[tuple[str, str]]) -> list[list[str]]:
    parent = {n: n for n in nodes}

    def find(x: str) -> str:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in edges:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    groups: dict[str, list[str]] = defaultdict(list)
    for n in nodes:
        groups[find(n)].append(n)
    return sorted(groups.values(), key=len, reverse=True)


def analyse(g: Graph) -> dict:
    # Modules without declarations of their own only gather imports.
    aggregators = sorted(m for m in g.modules if not g.decls.get(m))
    mods = set(g.modules) - set(aggregators)
    pair_uses: Counter = Counter()            # (A, B) directed -> declaration-level uses
    pair_statement: Counter = Counter()
    for sm, _, tm, _, in_type in g.uses:
        pair_uses[(sm, tm)] += 1
        if in_type:
            pair_statement[(sm, tm)] += 1
    undirected = {tuple(sorted(p)) for p in pair_uses}
    comps = components(sorted(mods), undirected)
    touched = {m for p in undirected for m in p}
    isolated = sorted(mods - touched)
    used_by_none = sorted(m for m in mods if not any(t == m for (_, t) in pair_uses))
    uses_none = sorted(m for m in mods if not any(s == m for (s, _) in pair_uses))

    # Field matrix: rows use columns, counted in declaration-level uses and in module pairs.
    fm_uses = {a: Counter() for a in FIELD_NAMES}
    fm_pairs = {a: Counter() for a in FIELD_NAMES}
    for (sm, tm), n in pair_uses.items():
        fa, fb = g.fields[sm], g.fields[tm]
        fm_uses[fa][fb] += n
        fm_pairs[fa][fb] += 1

    # Hub declarations: used by the most distinct other modules.
    users: dict[tuple[str, str], set[str]] = defaultdict(set)
    for sm, _, tm, td, _ in g.uses:
        users[(tm, td)].add(sm)
    def hub_row(tm: str, td: str, us: set[str]) -> dict:
        outside = {u for u in us if g.fields[u] != g.fields[tm]}
        return {"decl": td, "module": tm, "field": g.fields[tm], "modules": len(us),
                "outside_modules": len(outside),
                "fields": len({g.fields[u] for u in us} | {g.fields[tm]})}

    hub_rows = [hub_row(tm, td, us) for (tm, td), us in
                sorted(users.items(), key=lambda kv: (-len(kv[1]), kv[0][1]))[:40]]
    cross_hubs = sorted((hub_row(tm, td, us) for (tm, td), us in users.items()),
                        key=lambda h: (-h["fields"], -h["outside_modules"], h["decl"]))[:40]

    # Reachability between key modules through chains of uses.
    succ: dict[str, set[str]] = defaultdict(set)
    for sm, tm in pair_uses:
        succ[sm].add(tm)

    def reach(start: str) -> set[str]:
        seen, stack = set(), [start]
        while stack:
            for nxt in succ[stack.pop()]:
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return seen

    keys = [f"Unification.{k}" for k in KEY_MODULES if f"Unification.{k}" in mods]
    reaches = {m: reach(m) for m in sorted(mods)}
    key_reach = {a: {b: ("D" if (a, b) in pair_uses else "t" if b in reaches[a] else "")
                     for b in keys if b != a} for a in keys}
    # For key pairs with no chain either way: modules whose theorems depend on both.
    key_common = {}
    for i, a in enumerate(keys):
        for b in keys[i + 1:]:
            if not key_reach[a][b] and not key_reach[b][a]:
                key_common[f"{a} {b}"] = sorted(m for m, rs in reaches.items() if a in rs and b in rs)

    # Field pairs, unordered, with their joins in either direction.
    field_pairs = []
    for i, a in enumerate(FIELD_NAMES):
        for b in FIELD_NAMES[i + 1:]:
            if "other" in (a, b):
                continue
            n_uses = fm_uses[a][b] + fm_uses[b][a]
            n_pairs = fm_pairs[a][b] + fm_pairs[b][a]
            examples = sorted(
                ((n, sm, tm) for (sm, tm), n in pair_uses.items()
                 if {g.fields[sm], g.fields[tm]} == {a, b}), reverse=True)[:3]
            field_pairs.append({"a": a, "b": b, "uses": n_uses, "module_pairs": n_pairs,
                                "examples": [f"{s} → {t} ({n})" for n, s, t in examples]})
    field_pairs.sort(key=lambda r: (r["module_pairs"], r["uses"]))

    # Direct imports from which nothing is used.
    idle_imports = []
    for m in g.modules:
        for imp in sorted(g.imports.get(m, ())):
            if m in mods and imp in mods and (m, imp) not in pair_uses:
                idle_imports.append((m, imp))

    # Modules that use RegistrationCore, the shared time model.
    core = "Unification.RegistrationCore"
    core_users = sorted(sm for (sm, tm) in pair_uses if tm == core)

    field_sizes = Counter(g.fields[m] for m in mods)
    statement_pairs = sum(1 for p in pair_uses if pair_statement[p])
    return {
        "modules": len(mods),
        "aggregators": aggregators,
        "declarations": sum(len(v) for v in g.decls.values()),
        "declaration_uses": len(g.uses),
        "directed_pairs": len(pair_uses),
        "directed_pairs_in_statements": statement_pairs,
        "joined_pairs": len(undirected),
        "components": [len(c) for c in comps],
        "largest_component": len(comps[0]) if comps else 0,
        "isolated": isolated,
        "used_by_none": used_by_none,
        "uses_none": uses_none,
        "field_sizes": {f: field_sizes.get(f, 0) for f in FIELD_NAMES},
        "field_assignment": dict(Counter(g.field_source[m] for m in mods)),
        "fields": {m: f for m, f in g.fields.items() if m in mods},
        "field_uses": {a: dict(fm_uses[a]) for a in FIELD_NAMES},
        "field_module_pairs": {a: dict(fm_pairs[a]) for a in FIELD_NAMES},
        "field_pairs": field_pairs,
        "hubs": hub_rows,
        "cross_field_hubs": cross_hubs,
        "key_reach": key_reach,
        "key_common": key_common,
        "idle_imports": idle_imports,
        "registration_core_users": core_users,
        "small_components": [c for c in comps[1:] if len(c) > 1],
    }


def short(m: str) -> str:
    return m.removeprefix("Unification.")


def matrix(rows: dict, title: str) -> list[str]:
    names = [f for f in FIELD_NAMES if any(rows[f].values()) or any(rows[r].get(f) for r in FIELD_NAMES)]
    out = [f"| {title} | " + " | ".join(names) + " |", "| --- |" + " ---: |" * len(names)]
    for a in names:
        out.append(f"| **{a}** | " + " | ".join(str(rows[a].get(b, 0)) for b in names) + " |")
    return out


def render(r: dict, generated: str, commit: str) -> str:
    few = [p for p in r["field_pairs"] if p["module_pairs"] <= FEW]
    lines = [
        "# Connectivity of the Lean library",
        "",
        f"<!-- Generated by tools/connectivity.py on {generated} at commit {commit}. Do not edit by hand. -->",
        "",
        f"Generated by `tools/connectivity.py` on {generated} (commit `{commit}`). Do not edit by hand.",
        "",
        "A **join** from module A to module B is a written declaration in A whose statement or proof "
        "refers to a written declaration in B. Imports do not count. Generated constants (proof terms "
        "`_proof_n`, equation lemmas, matchers, constructors, recursors, projections) are credited to the "
        "declaration they belong to. The graph covers every `Unification.*` and `Whole.*` module "
        f"imported by `Unification.lean`, less {len(r['aggregators'])} modules that only gather imports "
        "(" + ", ".join(f"`{m}`" for m in r["aggregators"]) + ").",
        "",
        "To regenerate (needs a built `Unification`, which is the slow part; the walk itself takes under a minute; not part of `verify.sh`):",
        "",
        "```sh",
        "(cd lean/mathlib && lake build Unification)",
        "python3 tools/connectivity.py --update",
        "```",
        "",
        "## Numbers",
        "",
        f"- Modules: {r['modules']}; written declarations: {r['declarations']:,}.",
        f"- Cross-module declaration uses: {r['declaration_uses']:,}, over {r['directed_pairs']:,} "
        f"ordered module pairs ({r['directed_pairs_in_statements']:,} of them with a use in a statement, "
        f"not only in a proof).",
        f"- Joined module pairs (either direction): {r['joined_pairs']:,} of "
        f"{r['modules'] * (r['modules'] - 1) // 2:,} possible.",
        f"- Connected components: {len(r['components'])}. Largest: {r['largest_component']} modules. "
        f"Isolated (no join in or out): {len(r['isolated'])}.",
        f"- Modules nothing else uses: {len(r['used_by_none'])}. Modules that use nothing from another "
        f"module: {len(r['uses_none'])}.",
        f"- Modules using `RegistrationCore` (the shared time model): {len(r['registration_core_users'])}"
        + (": " + ", ".join(f"`{short(m)}`" for m in r["registration_core_users"]) if r["registration_core_users"] else "")
        + ".",
        "",
        "## Fields",
        "",
        "Modules are assigned to fields by the name patterns in `tools/connectivity.py` (`NAME_RULES`, "
        "`OVERRIDES`), "
        "falling back to keywords in the module docstring. "
        f"Assigned by name: {r['field_assignment'].get('name', 0)}, by docstring: "
        f"{r['field_assignment'].get('doc', 0)}, unassigned: {r['field_assignment'].get('none', 0)}. "
        "Correct the map in the tool when a module sits in the wrong field.",
        "",
        "| Field | Modules | Covers |",
        "| --- | ---: | --- |",
    ]
    for name, desc in FIELDS:
        lines.append(f"| {name} | {r['field_sizes'][name]} | {desc} |")
    lines += ["", "### Declaration uses between fields", "",
              "Row field uses column field. The diagonal counts joins between different modules of one field.", ""]
    lines += matrix({a: r["field_uses"][a] for a in FIELD_NAMES}, "uses ↓ / used →")
    lines += ["", "### Joined module pairs between fields", ""]
    lines += matrix({a: r["field_module_pairs"][a] for a in FIELD_NAMES}, "uses ↓ / used →")
    lines += [
        "",
        "## The to-do list: field pairs with few or no joins",
        "",
        f"Unordered field pairs with at most {FEW} joined module pairs, fewest first. Each is a place "
        "where a theorem using both sides is missing.",
        "",
        "| Fields | Module pairs | Declaration uses | Strongest existing joins |",
        "| --- | ---: | ---: | --- |",
    ]
    for p in few:
        ex = "; ".join(f"`{short(e.split(' → ')[0])}` → `{short(e.split(' → ')[1])}`" for e in p["examples"]) or "none"
        lines.append(f"| {p['a']} – {p['b']} | {p['module_pairs']} | {p['uses']} | {ex} |")
    if not few:
        lines.append("| (none) | | | |")
    lines += [
        "",
        "## Hub declarations",
        "",
        "Declarations used by the most distinct other modules.",
        "",
        "| Declaration | Module | Field | Modules using it | Fields reached |",
        "| --- | --- | --- | ---: | ---: |",
    ]
    for h in r["hubs"][:30]:
        lines.append(f"| `{h['decl'].removeprefix('Unification.')}` | `{short(h['module'])}` | "
                     f"{h['field']} | {h['modules']} | {h['fields']} |")
    lines += [
        "",
        "### Across fields",
        "",
        "Declarations ranked by the number of fields whose modules use them (counting their own), "
        "then by the number of using modules outside their own field.",
        "",
        "| Declaration | Module | Field | Fields reached | Modules outside its field | All modules |",
        "| --- | --- | --- | ---: | ---: | ---: |",
    ]
    for h in r["cross_field_hubs"][:30]:
        lines.append(f"| `{h['decl'].removeprefix('Unification.')}` | `{short(h['module'])}` | "
                     f"{h['field']} | {h['fields']} | {h['outside_modules']} | {h['modules']} |")
    keys = list(r["key_reach"])
    lines += [
        "",
        "## The spine's key modules",
        "",
        "Row module against column module: **D** the row uses a declaration of the column directly; "
        "**t** the row reaches the column through a chain of uses; **j** neither reaches the other, "
        "but some third module's theorems depend on both; **·** no theorem anywhere in the library "
        "depends on both. An empty cell: the column reaches the row.",
        "",
        "| uses ↓ / used → | " + " | ".join(f"{i + 1}" for i in range(len(keys))) + " |",
        "| --- |" + " :-: |" * len(keys),
    ]
    for i, a in enumerate(keys):
        cells = []
        for b in keys:
            if a == b:
                cells.append("—")
            else:
                v = r["key_reach"][a][b]
                if v or r["key_reach"][b][a]:
                    cells.append(v)
                else:
                    pair = f"{a} {b}" if f"{a} {b}" in r["key_common"] else f"{b} {a}"
                    cells.append("j" if r["key_common"][pair] else "·")
        lines.append(f"| {i + 1}. `{short(a)}` | " + " | ".join(cells) + " |")
    unjoined = [(a, b) for i, a in enumerate(keys) for b in keys[i + 1:]
                if not r["key_reach"][a][b] and not r["key_reach"][b][a]]
    never = [p for p, ms in r["key_common"].items() if not ms]
    lines += ["", f"Pairs of key modules with no chain of uses either way: {len(unjoined)} of "
              f"{len(keys) * (len(keys) - 1) // 2}. Of these, {len(never)} are depended on together "
              "by no module at all (**·**)."]
    lines += ["", "## Islands", "",
              f"Components other than the largest, with more than one module: {len(r['small_components'])}."]
    for c in r["small_components"][:30]:
        lines.append("- " + ", ".join(f"`{short(m)}`" for m in sorted(c)))
    lines += ["", f"Isolated modules ({len(r['isolated'])}): no declaration uses another module, "
              "and no other module uses any of its declarations.", ""]
    lines.append(", ".join(f"`{short(m)}`" for m in r["isolated"]) or "none")
    lines += ["", "## Imports with no use", "",
              f"{len(r['idle_imports'])} direct imports between repository modules where the importing "
              "module refers to no declaration of the imported one. Some carry only notation, simp sets, "
              "instances found by unification or a transitive import; the rest can go or be joined.", ""]
    for m, imp in r["idle_imports"]:
        lines.append(f"- `{short(m)}` imports `{short(imp)}`")
    lines += ["", "## Field of each module", "",
              "<details><summary>Assignment</summary>", ""]
    by_field = defaultdict(list)
    for m, f in r["fields"].items():
        by_field[f].append(short(m))
    for name in FIELD_NAMES:
        if by_field[name]:
            lines.append(f"- **{name}**: " + ", ".join(f"`{m}`" for m in sorted(by_field[name])))
    lines += ["", "</details>", ""]
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--edges", type=Path, help="read this edge list instead of running Lean")
    parser.add_argument("--update", action="store_true", help=f"write {DOC.relative_to(REPO_ROOT)}")
    parser.add_argument("--json", type=Path, metavar="OUT", help="dump the raw numbers as JSON")
    args = parser.parse_args(argv)

    edges = args.edges
    if edges is None:
        edges = DEFAULT_EDGES
        run_lean(edges)
    graph = read_edges(edges)
    result = analyse(graph)
    generated = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d")
    commit = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=REPO_ROOT,
                            capture_output=True, text=True).stdout.strip() or "unknown"
    if args.json:
        args.json.write_text(json.dumps(result, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"Wrote {args.json}", file=sys.stderr)
    text = render(result, generated, commit)
    if args.update:
        DOC.write_text(text, encoding="utf-8")
        print(f"Updated {DOC.relative_to(REPO_ROOT)} ({len(text.splitlines())} lines).")
    elif not args.json:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

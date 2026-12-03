#!/usr/bin/env python3
"""Generate manifest.json and spine_numbers.tex from graph/proof-graph.json."""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

OPEN_HYPOTHESIS_IDS = {
    "Unification.Hinge.H1", "Unification.Hinge.H2", "Unification.Hinge.ReynoldsLadder",
    "Unification.Hinge.H1.toTurbulentWhole", "Unification.Hinge.H1.toWholeUpstream",
    "Unification.Hinge.H2.toCodeBoundWhole", "Unification.Hinge.H2.toCodeShadowLayer",
    "Unification.Hinge.ReynoldsLadder.toWholeProductScaling",
    "Unification.Turbulence.TurbulentWhole", "Unification.Triads.ContinuumTurbulenceBridge",
    "Unification.QuantumClassical.WholeLawHypothesis", "Unification.Consciousness.WholeUpstream",
    "Unification.Consciousness.CodeBoundWhole", "Unification.Consciousness.CodeLayer",
    "Unification.Consciousness.DrivenWhole", "Unification.Consciousness.PushResponse",
    "Unification.CodeShadow.HasTriangleContent", "Unification.CodeShadow.CodeLayer",
    "Unification.CodeShadow.CodeLayer.ofLinearSurjection",
    "Unification.CodeShadow.SeparatedProductPolicy", "Unification.CodeShadow.shadowPolicy",
    "Unification.Collapse.CollapseReadout", "Unification.Cosmology.CosmicBoundedWhole",
    "Unification.Cosmology.maxCosmicRe", "Unification.InfiniteWhole.BoundedRateChannel",
    "Unification.InfiniteWhole.BoundedRateChannel.ofCodeLayer",
    "Unification.Restoring.RestoresAfterEachProduct", "Whole.InverseModScalars",
    "Unification.Platonic.ingress", "Unification.Synchrony.advectedLawSync",
}

EXTERNAL_INPUT_IDS = {
    "Unification.Registration.WholeProductScaling", "Unification.CodeShadow.NineFourthsScaling",
    "Whole.record_side_nine_fourths", "Unification.Quantum.hbar_record_side_exponent",
    "Whole.k41_maximal_record_side",
}

PHYSICAL_PRINCIPLE_IDS = {
    "Unification.Simultaneity.EinsteinBoostPostulates", "Unification.Simultaneity.LightRoundTrip",
    "Unification.Simultaneity.SuppliedCentralClock", "Unification.Simultaneity.GlobalCentralClock",
    "Unification.Landauer.ThermodynamicProcess", "Unification.Landauer.ThermalBath",
    "Unification.Landauer.MemoryRegistrarModel", "Unification.Registration.Registrar",
    "Unification.Turbulence.KolmogorovScaling", "Unification.Turbulence.ViscousClock",
    "Unification.Turbulence.TurbulentFlow", "Unification.Jacobson.HorizonGeometry",
    "Unification.Jacobson.HorizonThermo", "Unification.Jacobson.SpacetimeDiffGeom",
    "Unification.Jacobson.SpacetimeHorizonField", "Unification.Geometry.Region",
    "Unification.Geometry.Pencils", "Unification.Geometry.Equilibrium",
    "Unification.Geometry.Clausius", "Unification.BlackHole.PhysicalConstants",
    "Unification.BlackHole.StaticRegistrar", "Unification.KerrNewman.BLStaticRegistrar",
    "Unification.KerrNewman.ZAMORegistrar", "Unification.KerrNewman.AreaLawTransition",
    "Unification.KerrNewman.GreybodyEmissionChannel",
    "Unification.PageCurve.UnitaryEvaporationSchedule",
    "Unification.PageCurve.BekensteinBoundedSchedule",
    "Unification.PageCurve.TwoDesignEnsemble", "Unification.PageCurve.QuantumCodeShadow",
    "Unification.Cosmology.DeSitterStaticRegistrar", "Unification.Cosmology.FLRWHistory",
    "Unification.Cosmology.ConservedFLRW", "Unification.PhaseCascade.InertialCascadeRegime",
    "Unification.PhaseCascade.SignSymmetricEnsemble",
    "Unification.Collapse.UniformDensityPressure", "Unification.Quantum.RecordFunctional",
    "Unification.Quantum.EffectProbability", "Unification.Quantum.FiniteQuantumLaws",
    "Unification.Clocks.SyncProcess", "Unification.Clocks.CentralClock",
    "Unification.QuantumClassical.ClockedSinglePartLaw",
    "Unification.Metatime.RegisteredClock",
}


def enrich_tiers(graph: dict) -> dict:
    """Compute transitive dependency tier for every declaration in graph['decls']."""
    decls = graph["decls"]
    rev: dict[int, list[int]] = defaultdict(list)
    for src, dst in graph["edges"]:
        rev[dst].append(src)

    def spread(seed_ids: set[str]) -> set[int]:
        seen: set[int] = set()
        stack = [i for i, d in enumerate(decls) if d["id"] in seed_ids]
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            for p in rev.get(u, []):
                if p not in seen:
                    stack.append(p)
        return seen

    open_reach = spread(OPEN_HYPOTHESIS_IDS)
    ext_reach = spread(EXTERNAL_INPUT_IDS)
    phys_reach = spread(PHYSICAL_PRINCIPLE_IDS)

    for i, d in enumerate(decls):
        if i in open_reach:
            d["tier"] = "open_hypothesis"
        elif i in ext_reach:
            d["tier"] = "external_input"
        elif i in phys_reach:
            d["tier"] = "physical_principle"
        else:
            d["tier"] = "pure_math"
    return graph


def build_manifest(graph: dict) -> dict:
    modules = graph["modules"]
    decls = graph["decls"]
    edges = graph["edges"]

    adj: dict[int, list[int]] = defaultdict(list)
    rev: dict[int, list[int]] = defaultdict(list)
    for src, dst in edges:
        adj[src].append(dst)
        rev[dst].append(src)

    id_to_idx = {d["id"]: i for i, d in enumerate(decls)}

    def reachable_down(start_id: str) -> set[int]:
        if start_id not in id_to_idx:
            return set()
        seen: set[int] = set()
        stack = [id_to_idx[start_id]]
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            stack.extend(adj[cur])
        return seen

    def reachable_up(seed_idx: int) -> set[int]:
        seen: set[int] = set()
        stack = [seed_idx]
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            stack.extend(rev[cur])
        return seen

    chain_reach = reachable_down("Unification.Chain.unification")
    spine_reach = reachable_down("Unification.Spine.spine")

    layer_counts: dict[str, Counter] = defaultdict(Counter)
    tier_counts: Counter = Counter()
    axiom_violations: list[str] = []
    missing_docs = 0

    for i, d in enumerate(decls):
        mod = modules[d["m"]]
        layer = mod["layer"]
        layer_counts[layer]["total"] += 1
        layer_counts[layer][d["k"]] += 1
        tier = d.get("tier") or "unknown"
        tier_counts[tier] += 1
        if not d.get("doc"):
            missing_docs += 1
        bad_ax = set(d.get("ax", [])) - ALLOWED_AXIOMS
        if bad_ax:
            axiom_violations.append(f"{d['id']}: {sorted(bad_ax)}")

    mod_reach = Counter()
    mod_total = Counter()
    for i, d in enumerate(decls):
        mod_id = modules[d["m"]]["id"]
        mod_total[mod_id] += 1
        if i in spine_reach:
            mod_reach[mod_id] += 1

    unlinked_modules = sorted(
        m["id"]
        for m in modules
        if m["decls"] > 0 and mod_reach[m["id"]] == 0
    )

    hypothesis_cones: list[dict] = []
    for i, d in enumerate(decls):
        if d.get("role") == "hypothesis":
            cone = reachable_up(i)
            thm_cone = sum(1 for idx in cone if decls[idx]["k"] == "theorem")
            mod_cone = len({modules[decls[idx]["m"]]["id"] for idx in cone})
            hypothesis_cones.append(
                {
                    "id": d["id"],
                    "kind": d["k"],
                    "tier": d.get("tier"),
                    "module": modules[d["m"]]["id"],
                    "downstream_decls": len(cone),
                    "downstream_theorems": thm_cone,
                    "downstream_modules": mod_cone,
                }
            )
    hypothesis_cones.sort(key=lambda row: (-row["downstream_theorems"], row["id"]))

    return {
        "commit": graph.get("commit"),
        "generated": graph.get("generated"),
        "module_count": len(modules),
        "decl_count": len(decls),
        "edge_count": len(edges),
        "module_edge_count": len(graph.get("moduleEdges", [])),
        "theorem_count": sum(1 for d in decls if d["k"] == "theorem"),
        "def_count": sum(1 for d in decls if d["k"] == "def"),
        "structure_count": sum(1 for d in decls if d["k"] == "structure"),
        "layers": {k: dict(v) for k, v in sorted(layer_counts.items())},
        "tiers": dict(tier_counts),
        "reachability": {
            "chain_decls": len(chain_reach),
            "chain_theorems": sum(1 for i in chain_reach if decls[i]["k"] == "theorem"),
            "spine_decls": len(spine_reach),
            "spine_theorems": sum(1 for i in spine_reach if decls[i]["k"] == "theorem"),
        },
        "unlinked_modules": unlinked_modules,
        "missing_decl_docs": missing_docs,
        "missing_module_docs": sum(1 for m in modules if not m.get("doc")),
        "axiom_violations": axiom_violations,
        "hypothesis_cones": hypothesis_cones,
    }


def format_tex_macros(manifest: dict) -> str:
    whole = manifest["layers"].get("Whole", {})
    unif = manifest["layers"].get("Unification", {})
    tiers = manifest["tiers"]
    reach = manifest["reachability"]
    commit = str(manifest.get("commit") or "unknown")
    lines = [
        "% Auto-generated by scripts/emit_spine_macros.py from graph/proof-graph.json",
        f"% Source commit: {commit}",
        f"\\newcommand{{\\SpineCommit}}{{{commit}}}",
        f"\\newcommand{{\\SpineModules}}{{{manifest['module_count']}}}",
        f"\\newcommand{{\\SpineDecls}}{{{manifest['decl_count']}}}",
        f"\\newcommand{{\\SpineTheorems}}{{{manifest['theorem_count']}}}",
        f"\\newcommand{{\\SpineEdges}}{{{manifest['edge_count']}}}",
        f"\\newcommand{{\\WholeTheorems}}{{{whole.get('theorem', 0)}}}",
        f"\\newcommand{{\\UnificationTheorems}}{{{unif.get('theorem', 0)}}}",
        f"\\newcommand{{\\ChainReachDecls}}{{{reach['chain_decls']}}}",
        f"\\newcommand{{\\SpineReachDecls}}{{{reach['spine_decls']}}}",
        f"\\newcommand{{\\PureMathDecls}}{{{tiers.get('pure_math', 0)}}}",
        f"\\newcommand{{\\PhysicalPrincipleDecls}}{{{tiers.get('physical_principle', 0)}}}",
        f"\\newcommand{{\\ExternalInputDecls}}{{{tiers.get('external_input', 0)}}}",
        f"\\newcommand{{\\OpenHypothesisDecls}}{{{tiers.get('open_hypothesis', 0)}}}",
        f"\\newcommand{{\\UnlinkedModuleCount}}{{{len(manifest['unlinked_modules'])}}}",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    root = Path(__file__).resolve().parents[1]
    parser.add_argument("--graph", type=Path, default=root / "graph" / "proof-graph.json")
    parser.add_argument("--manifest", type=Path, default=root / "graph" / "manifest.json")
    parser.add_argument("--tex", type=Path, default=root / "graph" / "spine_numbers.tex")
    parser.add_argument("--enrich-graph", action="store_true", help="Write computed tier field back into proof-graph.json.")
    args = parser.parse_args()

    graph = json.loads(args.graph.read_text())
    enrich_tiers(graph)
    if args.enrich_graph:
        args.graph.write_text(json.dumps(graph, separators=(",", ":")) + "\n")
    manifest = build_manifest(graph)
    args.manifest.parent.mkdir(parents=True, exist_ok=True)
    args.manifest.write_text(json.dumps(manifest, indent=2) + "\n")
    args.tex.write_text(format_tex_macros(manifest))
    print(
        f"manifest: {manifest['module_count']} modules, {manifest['decl_count']} decls "
        f"({manifest['theorem_count']} theorems; Whole={manifest['layers'].get('Whole', {}).get('theorem', 0)}, "
        f"Unification={manifest['layers'].get('Unification', {}).get('theorem', 0)}), "
        f"tiers={manifest['tiers']}, axiom_violations={len(manifest['axiom_violations'])}"
    )
    return 1 if manifest["axiom_violations"] else 0


if __name__ == "__main__":
    raise SystemExit(main())

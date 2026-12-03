# Anthropic’s Lean formalization of Fermat’s Last Theorem

Anthropic announced the proof on 4 September 2026. This survey reads the repository’s README and targeted source files at `6e837e75355538c7f80bab5b956861e86c4eacc2`. Findings are based on pinned GitHub files and targeted code search. [Announcement][announced] · [Pinned tree][tree] · [README.md:3–9][readme]

| Project | Lean | Mathlib |
| --- | --- | --- |
| Anthropic FLT | `v4.33.1` | `v4.33.0`, `db584cd6d46c92f209a44c0f1c829460d327499d` · [lean-toolchain:1][toolchain] · [lakefile.lean:12][lakepin] |
| Nine-fourths | `v4.34.1` | `d13f23b723b8a846827a245b89c10fc7d3f11612` · [lean-toolchain:1](../lean-toolchain#L1) · [lake-manifest.json:4–13](../lake-manifest.json#L4-L13) |

**Completeness.** `fermat_last_theorem` states that positive naturals satisfy `a ^ n + b ^ n ≠ c ^ n` for `3 ≤ n`. Both `FLT.fermatLastTheorem` and `flt_mathlib` inhabit Mathlib’s `FermatLastTheorem`. I did not rerun `#print axioms`. Upstream reports no matching prebuilt Mathlib and a 5 h 32 min build at 96 jobs. The README reports the guarded output `'fermat_last_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]`. The guard applies to `fermat_last_theorem` and excludes `sorryAx` from its dependencies. The README reports no `sorry` in the package. Comparator deliberately uses `sorry` in its separate Mathlib-only challenge for both formulations. The README also reports a comparator replay and an independent nanoda check. [Theorems/Thm_fermat_last_theorem.lean:128][flt] · [Theorems/Thm_FLT_fermatLastTheorem.lean:136][mathflt] · [FinalCheck.lean:1–8][final] · [README.md:19–46][audited] · [verification/comparator/Challenge.lean:1–14][challenge] · [README.md:73–82][buildcost]

## 1. Trace determination

- **Brauer–Nesbitt.** `BrauerNesbitt.nonempty_linearEquiv_of_actionTrace_eq` gives an intertwining algebra-module equivalence for finite-dimensional semisimple modules with equal action traces over a characteristic-zero field. `BrauerNesbitt.nonempty_linearEquiv_of_forall_trace_of_eq` specializes this to agreement on every element of an arbitrary monoid. The file imports only Mathlib, so it is a standalone port candidate. Over any field, `BrauerNesbitt.exists_linearEquiv_of_span_range_eq_top_of_trace_eq` proves the intertwiner under the stronger full-endomorphism-span hypotheses (and a nontrivial first space). Its proof imports Mathlib modules and `P2M.Util`, so the relevant proof can be isolated with its wrapper. [Definitions/Def_RepTheory_BrauerNesbitt_TraceCharZero.lean:1–8][bnimport] · [same file:311–313][bncontext] · [410–448][bn] · [Theorems/Thm_BrauerNesbitt_exists_linearEquiv_of_span_range_eq_top_of_trace_eq.lean:5–11][span] · [P2M/Sol/S_BrauerNesbitt_exists_linearEquiv_of_span_range_eq_top_of_trace_eq.lean:1–12][spanimports]
- **Chebotarev input.** `NumberField.exists_prime_isArithFrobAt_of_isGalois` realizes a specified automorphism as arithmetic Frobenius over ℤ at a prime outside a finite set, with the field hypotheses in its signature. `FrobeniusDensity.exists_isFrobeniusAt_conj_mem_of_le_ker` matches conjugates in finite quotients of `Gal(ℚ̄/ℚ)`. The separate `FrobeniusDensity.statement` realizes a generator of each cyclic subgroup up to conjugacy at primes outside a finite set for finite Galois extensions of ℚ. These are the precise existence inputs. The quotient lemma pulls in number-field and valuation results through its proof imports. [Theorems/Thm_NumberField_exists_prime_isArithFrobAt_of_isGalois.lean:11–15][nf] · [Theorems/Thm_FrobeniusDensity_exists_isFrobeniusAt_conj_mem_of_le_ker.lean:9–16][density] · [Theorems/Thm_FrobeniusDensity_statement.lean:7–8][cyclic] · [Definitions/Def_TaylorWiles_Primes.lean:67–73][cyclicdef] · [P2M/Sol/S_FrobeniusDensity_exists_isFrobeniusAt_conj_mem_of_le_ker.lean:1–5][densityimports]
- **From Frobenius to representations.** `ResidualGaloisRep.trace_eq_of_trace_frobenius_eq` extends agreement outside a finite set to all elements for rank-two, finite-level representations over a field. Composing it with `ResidualGaloisRep.isEquiv_of_isAbsolutelyIrreducible_of_trace_eq` gives equivalence when both are absolutely irreducible. `GaloisRepAdic.trace_eq_of_trace_frobenius_eq` gives all-element trace equality for rank-two adically continuous actions over a Noetherian local ring. The direct theorem `GaloisRep.exists_conj_eq_of_charpoly_frobenius_eq_of_galoisFactorsThroughFiniteLevel` conjugates finite-level `GL₂(ℂ)` representations from Frobenius characteristic polynomials (trace and determinant). Its proof calls `Representation.exists_conj_eq_of_charpoly_eq_of_finite_range`. These modules can be imported at the upstream pin with their dependency closure, including Frobenius infrastructure for the Galois steps. I found no general Frobenius-trace-only conjugacy theorem in the targeted search. [Theorems/Thm_ResidualGaloisRep_trace_eq_of_trace_frobenius_eq.lean:12–18][restr] · [Definitions/Def_GaloisRep_Residual.lean:17–32][resd] · [Theorems/Thm_ResidualGaloisRep_isEquiv_of_isAbsolutelyIrreducible_of_trace_eq.lean:6–11][rese] · [Theorems/Thm_GaloisRepAdic_trace_eq_of_trace_frobenius_eq.lean:9–16][adic] · [Definitions/Def_GaloisRep_Adic.lean:9–28][adicd] · [Theorems/Thm_GaloisRep_exists_conj_eq_of_charpoly_frobenius_eq_of_galoisFactorsThroughFiniteLevel.lean:14–23][conj] · [its proof:124–171][conjp] · [Theorems/Thm_Representation_exists_conj_eq_of_charpoly_eq_of_finite_range.lean:10–15][finiteconj]

**Proposed bridge beside `Unification.Quantum.wordTrace_is_loop_sum`.** For finite label and vertex types, the existing `wordTrace` evaluates to the trace of a matrix product. `clockRecord_iff_closedLoops` characterizes diagonal clock invariants by their monomial support. Here is a statement sketch for simultaneous complex similarity, with `SemisimpleWordAction` standing for a missing predicate. [Unification/Quantum/Records.lean:143–172](../Unification/Quantum/Records.lean#L143-L172) · [same file:206–208](../Unification/Quantum/Records.lean#L206-L208)

```lean
theorem exists_conj_of_wordTrace_eq
    (A B : L → Matrix V V ℂ)
    (hA : SemisimpleWordAction A) (hB : SemisimpleWordAction B)
    (h : ∀ w : List L,
      ((w.map A).prod).trace = ((w.map B).prod).trace) :
    ∃ P : (Matrix V V ℂ)ˣ, ∀ l,
      B l = (P : Matrix V V ℂ) * A l * (↑(P⁻¹) : Matrix V V ℂ)
```

Build the two free-monoid actions on `V → ℂ`, define semisimplicity over `MonoidAlgebra ℂ (FreeMonoid L)`, relate matrix and linear-map traces, then convert the intertwiner to a matrix unit. The upstream helper `P2MW.S_Representation_exists_conj_eq_of_charpoly_eq_of_finite_range.P2mBN2C.exists_conj_eq_of_trace_eq` illustrates the trace and basis conversions for finite groups. A clock-orbit conclusion would require a separate argument for a diagonal unitary conjugator. [Definitions/Def_RepTheory_BrauerNesbitt_TraceCharZero.lean:421–448][bn] · [P2M/Sol/S_Representation_exists_conj_eq_of_charpoly_eq_of_finite_range.lean:94–120][matrixhelper] · [Unification/Quantum/Records.lean:150–164](../Unification/Quantum/Records.lean#L150-L164)

## 2. Modularity

`WeierstrassCurve.modularity_of_semistableModel` proves modularity for a chosen integral equation with nonzero discriminant and the stated semistability condition. `FreyPackage.frey_isModular` proves the Frey case. `WeierstrassCurve.IsModularModelOfLevel` asks for a normalized weight-two cusp form on Γ₀(N) whose `ModularFormClass.qCoeff` at each good prime away from N equals `WeierstrassCurve.apOfModel`, the point-count trace. `WeierstrassCurve.galoisTrace_frobenius_eq_apOfModel_of_isIntegralModelOf` identifies its reduction mod p with the Frobenius trace on p-torsion at good primes ℓ ≠ p. `FreyPackage.ModularRepOfLevel` uses congruence modulo a maximal ideal above p. [Theorems/Thm_WeierstrassCurve_modularity_of_semistableModel.lean:131][mod] · [Theorems/Thm_FreyPackage_frey_isModular.lean:131][frey] · [Definitions/Def_FLTPrelim_Modularity.lean:19–40][moddef] · [same file:70–102][modmodel] · [Theorems/Thm_WeierstrassCurve_galoisTrace_frobenius_eq_apOfModel_of_isIntegralModelOf.lean:12–17][ap] · [Definitions/Def_FLTPrelim_ModularRep.lean:62–69][fmodrep]

## 3. Coordination and audit

Prove2Me gave agents a shared theorem DAG for picking proof work, separate statement and proof files, and natural-language search for reuse. `PROOF-PATH.md` is the reader’s route. The public HTML gives statements and dependency graphs from `Theorems/Thm_…` imports in proof modules, with generated explanatory text. [Anthropic announcement, “Formalizing Fermat’s Last Theorem,” lines 77–84][coord] · [PROOF-PATH.md:3–10][route] · [html/README-DOCS.md:3–8][webdocs] · [same file:23–35][edges]

`lake build` runs the guarded `FinalCheck` by default. The public tree has no `.github/workflows` and the Actions history shows Pages and Copilot runs. The published comparator and nanoda checks are separate commands. Nine-fourths already audits theorem coverage in `Whole` and `Unification` and has a prose coverage map. [lakefile.lean:23–25][target] · [FinalCheck.lean:1–8][final] · [Pinned tree][tree] · [Actions listing, lines 121–148][actions] · [README.md:84–100][runaudit] · [verify.sh:84–134](../verify.sh#L84-L134) · [ontology/COVERAGE.md:1–13](../../COVERAGE.md#L1-L13)

## 4. Dependency and attribution

Port the characteristic-zero file locally if the bridge is pursued. A direct FLT dependency would need a shared Lean and Mathlib pin, plus the transitive proof build for any Galois imports. Follow the Physlib pattern of pinned file and declaration provenance. Preserve applicable Apache-2.0 license and NOTICE text, mark modified files, and carry relevant per-file upstream credits from `ATTRIBUTION.md`, including Imperial, flt-regular and Mathlib where applicable. [lakefile.lean:12][lakepin] · [Definitions/Def_RepTheory_BrauerNesbitt_TraceCharZero.lean:1–8][bnimport] · [Bridges/PHYSLIB.md:16–31](../Bridges/PHYSLIB.md#L16-L31) · [LICENSE:90–116][license] · [NOTICE:1–33][notice] · [ATTRIBUTION.md:1–7][attrib]

[announced]: https://www.anthropic.com/research/formalizing-fermats-last-theorem?referrer_id=58b9a18a-3cfc-49bd-a7dd-e61b09080b39#:~:text=Sep%204%2C%202026
[coord]: https://www.anthropic.com/research/formalizing-fermats-last-theorem?referrer_id=58b9a18a-3cfc-49bd-a7dd-e61b09080b39#:~:text=Maintaining%20a%20directed%20acyclic%20graph
[actions]: https://github.com/anthropics/fermats-last-theorem/actions
[tree]: https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2
[readme]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#L3-L9
[buildcost]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#L73-L82
[audited]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#L19-L46
[toolchain]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/lean-toolchain#L1
[lakepin]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/lakefile.lean#L12
[final]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/FinalCheck.lean#L1-L8
[flt]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_fermat_last_theorem.lean#L128
[mathflt]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FLT_fermatLastTheorem.lean#L136
[challenge]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/verification/comparator/Challenge.lean#L1-L14
[bn]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_RepTheory_BrauerNesbitt_TraceCharZero.lean#L410-L448
[bncontext]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_RepTheory_BrauerNesbitt_TraceCharZero.lean#L311-L313
[bnimport]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_RepTheory_BrauerNesbitt_TraceCharZero.lean#L1-L8
[span]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_BrauerNesbitt_exists_linearEquiv_of_span_range_eq_top_of_trace_eq.lean#L5-L11
[spanimports]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_BrauerNesbitt_exists_linearEquiv_of_span_range_eq_top_of_trace_eq.lean#L1-L12
[nf]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_NumberField_exists_prime_isArithFrobAt_of_isGalois.lean#L11-L15
[density]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FrobeniusDensity_exists_isFrobeniusAt_conj_mem_of_le_ker.lean#L9-L16
[cyclic]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FrobeniusDensity_statement.lean#L7-L8
[cyclicdef]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_TaylorWiles_Primes.lean#L67-L73
[densityimports]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_exists_isFrobeniusAt_conj_mem_of_le_ker.lean#L1-L5
[restr]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ResidualGaloisRep_trace_eq_of_trace_frobenius_eq.lean#L12-L18
[resd]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_GaloisRep_Residual.lean#L17-L32
[rese]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ResidualGaloisRep_isEquiv_of_isAbsolutelyIrreducible_of_trace_eq.lean#L6-L11
[adic]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_GaloisRepAdic_trace_eq_of_trace_frobenius_eq.lean#L9-L16
[adicd]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_GaloisRep_Adic.lean#L9-L28
[conj]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_GaloisRep_exists_conj_eq_of_charpoly_frobenius_eq_of_galoisFactorsThroughFiniteLevel.lean#L14-L23
[conjp]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_GaloisRep_exists_conj_eq_of_charpoly_frobenius_eq_of_galoisFactorsThroughFiniteLevel.lean#L124-L171
[finiteconj]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Representation_exists_conj_eq_of_charpoly_eq_of_finite_range.lean#L10-L15
[matrixhelper]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Representation_exists_conj_eq_of_charpoly_eq_of_finite_range.lean#L94-L120
[moddef]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Modularity.lean#L19-L40
[modmodel]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Modularity.lean#L70-L102
[mod]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_modularity_of_semistableModel.lean#L131
[frey]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_frey_isModular.lean#L131
[ap]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_galoisTrace_frobenius_eq_apOfModel_of_isIntegralModelOf.lean#L12-L17
[fmodrep]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_ModularRep.lean#L62-L69
[route]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md#L3-L10
[webdocs]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/html/README-DOCS.md#L3-L8
[edges]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/html/README-DOCS.md#L23-L35
[target]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/lakefile.lean#L23-L25
[runaudit]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#L84-L100
[license]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/LICENSE#L90-L116
[notice]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/NOTICE#L1-L33
[attrib]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/ATTRIBUTION.md#L1-L7

## Ranked actions

1. **Build the word-trace bridge** (1–2 days). Port the standalone theorem on our pin and audit the intertwiner-to-matrix proof. [Brauer–Nesbitt module:410–448][bn] · [verify.sh:115–134](../verify.sh#L115-L134)
2. **Link the public textbook to checked declarations** (1–2 days for a pilot chapter). Map each formal claim to a qualified name, show dependency links, and gate those names with the existing audit. [Graph extraction][edges] · [verify.sh:84–96](../verify.sh#L84-L96)

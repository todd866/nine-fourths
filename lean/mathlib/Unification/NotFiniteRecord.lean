import Unification.CasimirNoAnomaly
import Unification.InfiniteWhole

/-!
# A Whole with the Dissipative Anomaly Is Not a Faithful Finite Structure in Its Record

Owner's target statement (4 Dec 2026): *a whole with the dissipative anomaly cannot be a faithful
finite structure living in its record*. This module assembles it from Lean that already exists.
It proves nothing new about either half; its work is to state both halves in one vocabulary and
put them under one anomaly hypothesis.

Dimension belongs to the record domain, never to the whole. The continuum whole here is the
finitely supported solenoidal Fourier law on the full wavevector lattice of a record domain with
three coordinate axes (`InfiniteWhole.fullSymTriadLaw`, `InfiniteWhole.fullTriadLaw`); every
finite structure is a cut of it.

## Parts

- **(A) Compact type excludes the anomaly** (`Unification.CasimirNoAnomaly`).
  A family of finite-dimensional viscous Euler–Arnold closures `g a`, each carrying a
  positive-definite ad-invariant inner product (`AdInvariantInner`, a positive Casimir), with
  initial Casimir norm `‖W_a(0)‖² ≤ Ω₀` and `ν_a → 0` along a filter `l`, has time-integrated
  energy dissipation `∫₀^T ε_a ≤ ν_a T Ω₀ → 0`. Contrapositive: a positive dissipation floor
  forces every closure along the limit to be of non-compact type.
  `anomaly_floor_eventually_noncompact`, `anomaly_family_not_compact_type`,
  `compact_type_family_has_no_anomaly_floor`.
- **(B) The continuum law has no finite record** (`Unification.InfiniteWhole`).
  No trilinear law of finite border rank on the whole agrees with the whole's law on every
  triple: `borderRank = ⊤`, and every finite record disagrees with the whole on some triple.
  `FaithfulFiniteRecord`, `no_faithful_finite_record_of`, `no_faithful_finite_record_symmetric`,
  `no_faithful_finite_record_raw`,
  `any_finite_record_is_a_cut`, `whole_law_has_no_finite_record`, `no_refining_finite_records`.
- **(C) Combined** (`anomaly_excludes_compact_finite_closure`). Under the floor
  `HasUniformAnomalyFloor l g S T` as an explicit hypothesis: eventually every closure is not
  of compact type (A), and no faithful finite record of the whole exists (B).

## How (C) composes, stated plainly

(A) and (B) act on different objects and neither feeds the other. (A) is about a family of
closure Lie algebras `g a` with a viscous Euler–Arnold flow; (B) is about trilinear laws on
the whole's function space. No existing theorem connects the two, so no proof term of one
passes through the other. `anomaly_excludes_compact_finite_closure` is the conjunction of the two
results under one anomaly hypothesis: its first conjunct needs (A) and every other conjunct
needs (B). The second half of the conjunction uses no hypothesis at all, so a faithful finite
record of the whole is ruled out with or without an anomaly. A composition in which (B) supplies
a hypothesis of (A), or the reverse, would need a bridge that does not exist in Lean yet.

## Remaining pieces (not in this module)

- **The S³ no-go for SO(4)-invariant norms.** (A) removes only closures of compact type. That a
  whole on the record domain S³ has no closure family at all, compact or not, once the norms are
  SO(4)-invariant, is a text proof in `docs/S3_NONCOMPACT_PROOF.md` (second-model text proof,
  not refereed), being formalised. With that piece the first conjunct of (C) strengthens from
  "no closure of compact type" to "no closure family".
- **The anomaly itself.** The floor `HasUniformAnomalyFloor l g S T` is a hypothesis here. That a
  dissipative anomaly occurs is proved for forced flows by Bruè and De Lellis, "Anomalous
  dissipation for the forced 3D Navier–Stokes equations", arXiv:2207.06301 (convex
  integration, on the record domain of the three-torus with uniformly bounded forcing). It
  enters here as a named input: a caller of `anomaly_excludes_compact_finite_closure` must supply
  that theorem's conclusion in the form of the floor. The unforced vanishing-viscosity case is
  open, and the convex-integration construction is not formalised.
- **A bridge from the closure family to the whole's law** (see the paragraph above).
-/

namespace Unification.NotFiniteRecord

open Unification.CasimirNoAnomaly
open Filter
open scoped Topology

noncomputable section

universe u v w

abbrev WholeSpace := InfiniteWhole.FullSolenoidalRealSpace

abbrev WholeTrilinearLaw := InfiniteWhole.TrilinearLaw WholeSpace WholeSpace WholeSpace

/-! ## Part A: a dissipative anomaly excludes closures of compact type -/

section PartA

variable {α : Type v} {l : Filter α}

/-- **(A), eventually-non-compact form.** For a family of finite-dimensional viscous
Euler–Arnold closures with uniformly bounded initial Casimir norm and vanishing viscosity, a
positive integrated dissipation floor on `[0, T]` forces every closure along the limit to carry
no positive-definite ad-invariant inner product. -/
theorem anomaly_floor_eventually_noncompact
    (g : α → Type u)
    [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, FiniteDimensional ℝ (g a)] [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    (S : (a : α) → ViscousEulerArnold (g a))
    (Ω₀ : ℝ) (hΩ₀ : 0 ≤ Ω₀) (hinit : ∀ a, ‖(S a).W 0‖ ^ 2 ≤ Ω₀)
    (hν : Tendsto (fun a => (S a).ν) l (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) (hfloor : HasUniformAnomalyFloor l g S T) :
    ∀ᶠ a in l, ¬ AdInvariantInner (g a) :=
  (anomaly_needs_noncompact_closure g S Ω₀ hΩ₀ hinit hν).2.2.2 T hT hfloor

/-- **(A), packaged.** Same hypotheses, with `l` non-trivial: the family has a time-integrated
dissipative anomaly on `[0, T]`, at least one closure is not of compact type, and every closure
along the limit is not of compact type.

`[l.NeBot]` is needed for the second conjunct: along the bottom filter every floor holds
vacuously, so a compact-type family carries one. -/
theorem anomaly_family_not_compact_type [l.NeBot]
    (g : α → Type u)
    [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, FiniteDimensional ℝ (g a)] [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    (S : (a : α) → ViscousEulerArnold (g a))
    (Ω₀ : ℝ) (hΩ₀ : 0 ≤ Ω₀) (hinit : ∀ a, ‖(S a).W 0‖ ^ 2 ≤ Ω₀)
    (hν : Tendsto (fun a => (S a).ν) l (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) (hfloor : HasUniformAnomalyFloor l g S T) :
    HasIntegratedAnomaly l g S T ∧
    (¬ ∀ a, AdInvariantInner (g a)) ∧
    ∀ᶠ a in l, ¬ AdInvariantInner (g a) := by
  have hanom : HasIntegratedAnomaly l g S T := hasIntegratedAnomaly_of_floor hfloor
  refine ⟨hanom, ?_, anomaly_floor_eventually_noncompact g S Ω₀ hΩ₀ hinit hν hT hfloor⟩
  obtain ⟨a, hn⟩ :=
    (anomaly_needs_noncompact_closure g S Ω₀ hΩ₀ hinit hν).2.2.1 T hT hanom
  exact fun hcomp => hn (hcomp a)

/-- **(A), contrapositive.** A family of compact-type closures with uniformly bounded initial
Casimir norm and vanishing viscosity has no positive integrated dissipation floor on any
`[0, T]` with `T ≥ 0`.

`[l.NeBot]` is needed: along the bottom filter every floor holds vacuously. -/
theorem compact_type_family_has_no_anomaly_floor [l.NeBot]
    (g : α → Type u)
    [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, FiniteDimensional ℝ (g a)] [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    (S : (a : α) → ViscousEulerArnold (g a))
    (Ω₀ : ℝ) (hΩ₀ : 0 ≤ Ω₀) (hinit : ∀ a, ‖(S a).W 0‖ ^ 2 ≤ Ω₀)
    (hν : Tendsto (fun a => (S a).ν) l (𝓝 0)) (hcomp : ∀ a, AdInvariantInner (g a)) :
    ∀ T : ℝ, 0 ≤ T → ¬ HasUniformAnomalyFloor l g S T := by
  intro T hT hfloor
  have hanom : HasIntegratedAnomaly l g S T := hasIntegratedAnomaly_of_floor hfloor
  exact ((anomaly_needs_noncompact_closure g S Ω₀ hΩ₀ hinit hν).1 hcomp).2 T hT hanom

end PartA

/-! ## Part B: the continuum law has no finite record -/

section PartB

/-- A *faithful finite record* of size `r` of a trilinear law `L` on the whole's function space:
a trilinear law `law` of border rank at most `r` (the record size) that returns `L` on every
triple. -/
def FaithfulFiniteRecord (r : ℕ) (L : WholeTrilinearLaw) : Prop :=
  ∃ law : WholeTrilinearLaw, InfiniteWhole.HasBorderRankLe r law ∧ ∀ a b c, law a b c = L a b c

/-- A faithful finite record reproduces `L` as a law. -/
theorem FaithfulFiniteRecord.eq_law {r : ℕ} {L : WholeTrilinearLaw}
    (h : FaithfulFiniteRecord r L) : ∃ law : WholeTrilinearLaw,
      InfiniteWhole.HasBorderRankLe r law ∧ law = L := by
  obtain ⟨R, hR, hfaith⟩ := h
  exact ⟨R, hR, by ext a b c; exact hfaith a b c⟩

/-- Generic form of (B): a law with no finite border rank has no faithful finite record. -/
theorem no_faithful_finite_record_of {L : WholeTrilinearLaw}
    (hL : ∀ r : ℕ, ¬ InfiniteWhole.HasBorderRankLe r L) (r : ℕ) :
    ¬ FaithfulFiniteRecord r L := by
  intro h
  obtain ⟨R, hR, hRq⟩ := h.eq_law
  exact hL r (hRq ▸ hR)

/-- **(B), polarized continuum law.** No faithful finite record of any size of
`fullSymTriadLaw`. -/
theorem no_faithful_finite_record_symmetric (r : ℕ) :
    ¬ FaithfulFiniteRecord r InfiniteWhole.fullSymTriadLaw :=
  no_faithful_finite_record_of InfiniteWhole.fullSymTriadLaw_no_finite_borderRank r

/-- **(B), raw continuum law.** No faithful finite record of any size of `fullTriadLaw`. -/
theorem no_faithful_finite_record_raw (r : ℕ) :
    ¬ FaithfulFiniteRecord r InfiniteWhole.fullTriadLaw :=
  no_faithful_finite_record_of InfiniteWhole.fullTriadLaw_no_finite_borderRank r

/-- **(B), every finite record is a cut.** Any trilinear law of finite border rank on the
whole's function space disagrees with the whole's polarized law on some triple and with the
whole's raw law on some triple. -/
theorem any_finite_record_is_a_cut {r : ℕ} {R : WholeTrilinearLaw}
    (hR : InfiniteWhole.HasBorderRankLe r R) :
    (∃ a b c, R a b c ≠ InfiniteWhole.fullSymTriadLaw a b c) ∧
      ∃ a b c, R a b c ≠ InfiniteWhole.fullTriadLaw a b c := by
  obtain ⟨⟨-, hsym⟩, -, hraw⟩ := InfiniteWhole.continuum_finite_record_is_cut hR
  exact ⟨hsym, hraw⟩

/-- **(B), packaged.** For every cell type `Cell`: the whole's laws have border rank `⊤`, no
finite set of cells records them, and no faithful finite record exists. -/
theorem whole_law_has_no_finite_record {Cell : Type w} :
    InfiniteWhole.borderRank InfiniteWhole.fullSymTriadLaw = ⊤ ∧
    InfiniteWhole.borderRank InfiniteWhole.fullTriadLaw = ⊤ ∧
    (∀ R : Finset Cell, ¬ InfiniteWhole.HasBorderRankLe R.card InfiniteWhole.fullSymTriadLaw) ∧
    (∀ R : Finset Cell, ¬ InfiniteWhole.HasBorderRankLe R.card InfiniteWhole.fullTriadLaw) ∧
    (∀ r : ℕ, ¬ FaithfulFiniteRecord r InfiniteWhole.fullSymTriadLaw) ∧
    (∀ r : ℕ, ¬ FaithfulFiniteRecord r InfiniteWhole.fullTriadLaw) :=
  ⟨InfiniteWhole.fullSymTriadLaw_borderRank_eq_top, InfiniteWhole.fullTriadLaw_borderRank_eq_top,
    fun R hR => InfiniteWhole.fullSymTriadLaw_no_finite_borderRank R.card hR,
    fun R hR => InfiniteWhole.fullTriadLaw_no_finite_borderRank R.card hR,
    no_faithful_finite_record_symmetric, no_faithful_finite_record_raw⟩

/-- **(B), refining records.** However the record domain grows, a sequence of finite records
`law n`, each of size `(Rec n).card`, is a cut of the whole at every stage `n`: some triple
disagrees with the whole's polarized law and some triple disagrees with its raw law. -/
theorem no_refining_finite_records {Cell : Type w}
    (Rec : ℕ → Finset Cell) (law : ℕ → WholeTrilinearLaw)
    (hsize : ∀ n, InfiniteWhole.HasBorderRankLe (Rec n).card (law n)) :
    ∀ n, (∃ a b c, law n a b c ≠ InfiniteWhole.fullSymTriadLaw a b c) ∧
      ∃ a b c, law n a b c ≠ InfiniteWhole.fullTriadLaw a b c :=
  fun n => any_finite_record_is_a_cut (hsize n)

end PartB

/-! ## Part C: the combined theorem -/

/-- **(C) `anomaly_excludes_compact_finite_closure`.** A whole that has the dissipative
anomaly is not a faithful finite structure living in its record.

Hypothesis (the anomaly, explicit): the family of finite-dimensional viscous Euler–Arnold
closures `(g a, S a)` of the whole has a positive integrated dissipation floor on `[0, T]`
(`HasUniformAnomalyFloor l g S T`), with initial Casimir norm uniformly bounded by `Ω₀` and
viscosity tending to `0` along `l`.

Conclusion:
1. eventually every closure along `l` carries no positive-definite ad-invariant inner product,
   so no closure along the limit is of compact type — by (A);
2. no trilinear law of finite border rank on the whole's function space returns the whole's
   law on every triple, for the polarized and for the raw law — by (B);
3. both whole laws have border rank `⊤` — by (B).

Conjunct 1 uses the anomaly hypothesis and the bounds. Conjuncts 2 and 3 are theorems of the
whole and use none of them. The two results do not feed each other (see the module docstring).

Remaining pieces: the S³ no-go for SO(4)-invariant norms (`docs/S3_NONCOMPACT_PROOF.md`, text,
being formalised) is what would turn conjunct 1 into "no closure family"; the anomaly is proved
for forced flows by Bruè–De Lellis (arXiv:2207.06301) and is a named input here. -/
theorem anomaly_excludes_compact_finite_closure {α : Type v} {l : Filter α}
    (g : α → Type u)
    [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, FiniteDimensional ℝ (g a)] [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    (S : (a : α) → ViscousEulerArnold (g a))
    (Ω₀ : ℝ) (hΩ₀ : 0 ≤ Ω₀) (hinit : ∀ a, ‖(S a).W 0‖ ^ 2 ≤ Ω₀)
    (hν : Tendsto (fun a => (S a).ν) l (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) (hfloor : HasUniformAnomalyFloor l g S T) :
    (∀ᶠ a in l, ¬ AdInvariantInner (g a)) ∧
    (∀ r : ℕ, ¬ FaithfulFiniteRecord r InfiniteWhole.fullSymTriadLaw) ∧
    (∀ r : ℕ, ¬ FaithfulFiniteRecord r InfiniteWhole.fullTriadLaw) ∧
    InfiniteWhole.borderRank InfiniteWhole.fullSymTriadLaw = ⊤ ∧
    InfiniteWhole.borderRank InfiniteWhole.fullTriadLaw = ⊤ :=
  ⟨anomaly_floor_eventually_noncompact g S Ω₀ hΩ₀ hinit hν hT hfloor,
    no_faithful_finite_record_symmetric, no_faithful_finite_record_raw,
    InfiniteWhole.fullSymTriadLaw_borderRank_eq_top, InfiniteWhole.fullTriadLaw_borderRank_eq_top⟩

/-- **(C), non-trivial filter.** Same hypothesis along a non-bottom filter `l`. The closure
family has an integrated anomaly and is not of compact type even at one member, and each finite
record of the whole is a cut. -/
theorem anomaly_excludes_compact_finite_closure' {α : Type v} {l : Filter α} [l.NeBot]
    (g : α → Type u)
    [∀ a, NormedAddCommGroup (g a)] [∀ a, InnerProductSpace ℝ (g a)]
    [∀ a, FiniteDimensional ℝ (g a)] [∀ a, Bracket (g a) (g a)] [∀ a, IsRealLieAlgebra (g a)]
    (S : (a : α) → ViscousEulerArnold (g a))
    (Ω₀ : ℝ) (hΩ₀ : 0 ≤ Ω₀) (hinit : ∀ a, ‖(S a).W 0‖ ^ 2 ≤ Ω₀)
    (hν : Tendsto (fun a => (S a).ν) l (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) (hfloor : HasUniformAnomalyFloor l g S T) :
    HasIntegratedAnomaly l g S T ∧
    (¬ ∀ a, AdInvariantInner (g a)) ∧
    (∀ r : ℕ, ∀ R : WholeTrilinearLaw, InfiniteWhole.HasBorderRankLe r R →
      (∃ a b c, R a b c ≠ InfiniteWhole.fullSymTriadLaw a b c) ∧
        ∃ a b c, R a b c ≠ InfiniteWhole.fullTriadLaw a b c) ∧
    (∀ r : ℕ, ¬ FaithfulFiniteRecord r InfiniteWhole.fullSymTriadLaw) ∧
    (∀ r : ℕ, ¬ FaithfulFiniteRecord r InfiniteWhole.fullTriadLaw) := by
  obtain ⟨hanom, hnot, -⟩ :=
    anomaly_family_not_compact_type g S Ω₀ hΩ₀ hinit hν hT hfloor
  exact ⟨hanom, hnot, fun r R hR => any_finite_record_is_a_cut (r := r) (R := R) hR,
    no_faithful_finite_record_symmetric, no_faithful_finite_record_raw⟩

end

#print axioms Unification.NotFiniteRecord.anomaly_floor_eventually_noncompact
#print axioms Unification.NotFiniteRecord.anomaly_family_not_compact_type
#print axioms Unification.NotFiniteRecord.compact_type_family_has_no_anomaly_floor
#print axioms Unification.NotFiniteRecord.FaithfulFiniteRecord.eq_law
#print axioms Unification.NotFiniteRecord.no_faithful_finite_record_of
#print axioms Unification.NotFiniteRecord.no_faithful_finite_record_symmetric
#print axioms Unification.NotFiniteRecord.no_faithful_finite_record_raw
#print axioms Unification.NotFiniteRecord.any_finite_record_is_a_cut
#print axioms Unification.NotFiniteRecord.whole_law_has_no_finite_record
#print axioms Unification.NotFiniteRecord.no_refining_finite_records
#print axioms Unification.NotFiniteRecord.anomaly_excludes_compact_finite_closure
#print axioms Unification.NotFiniteRecord.anomaly_excludes_compact_finite_closure'

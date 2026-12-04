import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Units
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.ModularLattice
import Mathlib.Order.SupIndep
import Mathlib.Tactic.Ring
import Mathlib.Topology.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Euclidean ternary S³ no-go

"3D" names the **record domain** S³, not the dimension of the closure algebra. The theorem says
that a record carrying one `G`-irreducible type of dimension greater than 4, together with one
nonvanishing triple, admits no Euclidean ternary closure family.

## What is machine-checked

- A Euclidean 3-Lie bracket: a totally antisymmetric trilinear bracket with the fundamental
  identity and a positive-definite ad-invariant inner product (`IsEuclidean3Lie`).
- `derived_orthogonal`: the orthogonal of the derived algebra is the centre (text Lemma 1.2),
  from ad-invariance alone.
- `derivedAlg_ideal`: the fundamental identity makes the derived algebra an ideal.
- `equivariant_into_four_eq_zero`: an equivariant map from an irreducible module of dimension
  greater than 4 into a sup-independent sum of `G`-stable 4-dimensional submodules is zero.
  Each component is the quotient by the sum of the others, so the argument does not need the
  action to be isometric.
- `ternary_no_euclidean_closure`: no Euclidean ternary closure family exists. The image of the
  high type lands in the centre, the bracket of its images vanishes, and asymptotic consistency
  fights `L²`-faithfulness on the nonvanishing triple.
- `monoidHom_eq_one_of_pow_card`: the Lagrange half of text Lemma 4.2. It does not by itself
  make a connected group fix the ideals.

## Named inputs, and why they are not the conclusion

- **`A4Classification`.** For each closure algebra separately, the derived algebra is a
  sup-independent sum of `G`-stable submodules of dimension 4. This is the dimension-and-stability
  consequence of the `A₄` classification (Papadopoulos, arXiv:0804.2662; Gauntlett–Gutowski,
  arXiv:0804.3078; text (I1) and Lemma 4.2), not the isomorphism with the standard 4-bracket.
  Simplicity and pairwise orthogonality of the ideals are not required. `G`-stability is part of
  the input: divisibility of `SO(4)`, and the fact that automorphisms permute the simple ideals,
  are not formalised. The zero bracket satisfies the input (`a4Classification_zero`).
- **`TernaryRecordModel.bracketDatum`.** One vector of the high type sits in a nonvanishing
  triple. On `C^∞(S³)` this is Proposition 2.3 of `TERNARY_S3.md`, rechecked in
  `checks/s3_ternary_numbers.py`
  (`{x₁,x₂,x₃} = -x₄`; `{x₁x₂,x₃,x₄} = x₁²-x₂²` with squared `L²`-norm `π²/3`;
  `{x₁x₂,x₂x₃,x₃x₁} = -2 x₁x₂x₃x₄` with squared norm `π²/240`; the `H₃` pairing is `-π²/240`).
  The spherical integrals are not formalised. Antisymmetry of the text bracket moves the high
  type into the first slot; the datum is stated in that slot.
- **Not hollow.** `witnessModel` is a 5-dimensional irreducible of the signed permutation group
  with a nonzero triple, and `abelianIdentityFamily` maps it into the zero bracket on the same
  space. That family is Euclidean, classified, equivariant, surjective and `L²`-faithful, and it
  is not asymptotically consistent (`abelianIdentityFamily_not_consistent`). Surjectivity is part
  of the family and is not used in the contradiction.
-/

namespace Unification.TernaryS3

noncomputable section

open Filter Topology

abbrev Bracket (g : Type*) [AddCommGroup g] [Module ℝ g] :=
  g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] g

section BracketDefs

variable {g : Type*} [AddCommGroup g] [Module ℝ g]

/-- The centre, as the joint kernel of every `ad x y` in the third slot. -/
def centreOf (br : Bracket g) : Submodule ℝ g :=
  ⨅ x, ⨅ y, LinearMap.ker (br x y)

/-- The derived algebra, the span of all brackets. -/
def derivedAlg (br : Bracket g) : Submodule ℝ g :=
  Submodule.span ℝ {w | ∃ x y z, br x y z = w}

theorem mem_centreOf {br : Bracket g} {z : g} :
    z ∈ centreOf br ↔ ∀ x y, br x y z = 0 := by
  simp [centreOf, Submodule.mem_iInf, LinearMap.mem_ker]

lemma bracket_mem_derived {br : Bracket g} (x y z : g) :
    br x y z ∈ derivedAlg br :=
  Submodule.subset_span ⟨x, y, z, rfl⟩

lemma derivedAlg_zero : derivedAlg (0 : Bracket g) = ⊥ := by
  rw [derivedAlg, Submodule.span_eq_bot]
  rintro w ⟨_, _, _, hw⟩
  exact hw.symm

end BracketDefs

/-! ### Euclidean 3-Lie brackets -/

section Algebra

variable {g : Type*} [NormedAddCommGroup g] [InnerProductSpace ℝ g]

/-- A Euclidean Filippov algebra: totally antisymmetric trilinear bracket, fundamental identity,
and a positive-definite inner product for which every `ad x y` is skew. -/
structure IsEuclidean3Lie (br : Bracket g) : Prop where
  swap01 : ∀ x y z, br x y z = -br y x z
  swap12 : ∀ x y z, br x y z = -br x z y
  fundamental : ∀ x y u v w,
    br x y (br u v w) =
      br (br x y u) v w + br u (br x y v) w + br u v (br x y w)
  invariant : ∀ x y z w, inner ℝ (br x y z) w + inner ℝ z (br x y w) = 0

/-- Two adjacent sign flips give the cycle, so a third-slot identity is a first-slot identity. -/
lemma br_cycle {br : Bracket g} (h : IsEuclidean3Lie br) (x y z : g) :
    br x y z = br z x y := by
  rw [h.swap12, h.swap01, neg_neg]

lemma br_eq_zero_of_mem_centre {br : Bracket g} (h : IsEuclidean3Lie br) {z : g}
    (hz : z ∈ centreOf br) (x y : g) : br z x y = 0 := by
  rw [← br_cycle h, (mem_centreOf.mp hz) x y]

/-- **Text Lemma 1.2.** Ad-invariance puts the centre orthogonal to every bracket, and the
resulting identity `‖[x,y,w]‖² = 0` forces a vector orthogonal to the derived algebra into the
centre. -/
theorem derived_orthogonal {br : Bracket g} (h : IsEuclidean3Lie br) :
    (derivedAlg br)ᗮ = centreOf br := by
  ext w
  rw [Submodule.mem_orthogonal, mem_centreOf]
  constructor
  · intro hw x y
    have hcross : inner ℝ w (br x y (br x y w)) = 0 := by
      rw [real_inner_comm]
      exact hw _ (bracket_mem_derived x y (br x y w))
    have hinv := h.invariant x y w (br x y w)
    rw [hcross, add_zero] at hinv
    exact inner_self_eq_zero.mp hinv
  · intro hz u hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, b, c, rfl⟩ := hv
      have hinv := h.invariant a b c w
      rw [hz a b, inner_zero_right, add_zero] at hinv
      exact hinv
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- The fundamental identity says `ad x y` is a derivation, so it preserves the derived algebra. -/
theorem derivedAlg_ideal {br : Bracket g} (h : IsEuclidean3Lie br) (x y : g) :
    ∀ w ∈ derivedAlg br, br x y w ∈ derivedAlg br := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, t, s, rfl⟩ := hv
    rw [h.fundamental]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (bracket_mem_derived (br x y u) t s)
      (bracket_mem_derived u (br x y t) s))
      (bracket_mem_derived u t (br x y s))
  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hu

lemma isEuclidean3Lie_zero : IsEuclidean3Lie (0 : Bracket g) where
  swap01 := by intros; simp
  swap12 := by intros; simp
  fundamental := by intros; simp
  invariant := by intros; simp

end Algebra

/-! ### Automorphisms -/

section Automorphisms

variable {g : Type*} [AddCommGroup g] [Module ℝ g] {G : Type*} [Group G]

theorem act_mul_inv (ρ : G →* (g →ₗ[ℝ] g)) (σ : G) (x : g) :
    ρ σ (ρ σ⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem centre_invariant {br : Bracket g} (act : G →* (g →ₗ[ℝ] g))
    (aut : ∀ σ x y z, act σ (br x y z) = br (act σ x) (act σ y) (act σ z))
    (σ : G) {z : g} (hz : z ∈ centreOf br) : act σ z ∈ centreOf br := by
  rw [mem_centreOf] at hz ⊢
  intro x y
  have hx : x = act σ (act σ⁻¹ x) := (act_mul_inv act σ x).symm
  have hy : y = act σ (act σ⁻¹ y) := (act_mul_inv act σ y).symm
  rw [hx, hy, ← aut, hz, map_zero]

theorem derived_invariant {br : Bracket g} (act : G →* (g →ₗ[ℝ] g))
    (aut : ∀ σ x y z, act σ (br x y z) = br (act σ x) (act σ y) (act σ z))
    (σ : G) {w : g} (hw : w ∈ derivedAlg br) : act σ w ∈ derivedAlg br := by
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, y, z, rfl⟩ := hv
    rw [aut]
    exact Submodule.subset_span ⟨act σ x, act σ y, act σ z, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

end Automorphisms

/-! ### The A₄ input -/

section Classification

variable {g : Type*} [AddCommGroup g] [Module ℝ g] {G : Type*} [Group G]

/-- Dimension-and-stability form of the Euclidean `A₄` classification. The derived algebra is a
sup-independent sum of `G`-stable 4-dimensional submodules. Sup-independence is the directness
Schur uses; the summands are not required to be simple or pairwise orthogonal. `G`-stability is
inside the input because connectedness and divisibility of `SO(4)` are not formalised. -/
structure A4Classification (br : Bracket g) (act : G →* (g →ₗ[ℝ] g)) : Prop where
  classified : ∃ (n : ℕ) (I : Fin n → Submodule ℝ g),
    iSupIndep I ∧
    (⨆ i, I i) = derivedAlg br ∧
    (∀ i, Module.finrank ℝ (I i) = 4) ∧
    (∀ i, ∀ σ, ∀ v ∈ I i, act σ v ∈ I i)

theorem a4Classification_zero (act : G →* (g →ₗ[ℝ] g)) :
    A4Classification (0 : Bracket g) act :=
  ⟨⟨0, Fin.elim0, fun i => i.elim0, by rw [derivedAlg_zero, iSup_of_empty],
      fun i => i.elim0, fun i => i.elim0⟩⟩

/-- **Lagrange half of text Lemma 4.2.** A homomorphism into a finite group is trivial when every
element of the source is a `|H|`-th power. This does not show that a connected group fixes the
ideals: that still needs the permutation representation of Lemma 4.1 and divisibility of the
concrete group. -/
theorem monoidHom_eq_one_of_pow_card {H : Type*} [Group H] [Fintype H]
    (σ : G →* H) (h : ∀ g : G, ∃ r : G, r ^ Fintype.card H = g) : σ = 1 := by
  ext g
  obtain ⟨r, hr⟩ := h g
  calc σ g = σ (r ^ Fintype.card H) := by rw [hr]
    _ = (σ r) ^ Fintype.card H := map_pow σ r _
    _ = 1 := pow_card_eq_one
    _ = (1 : G →* H) g := (MonoidHom.one_apply g).symm

end Classification

/-! ### Schur for a sum of 4-dimensional modules -/

section Schur

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

lemma finsetUniv_sup_eq_iSup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [CompleteLattice α] (f : ι → α) :
    (Finset.univ : Finset ι).sup f = ⨆ i, f i := by
  rw [Finset.sup_eq_iSup]
  refine le_antisymm ?_ ?_
  · exact iSup_le fun i => iSup_le fun _ => le_iSup f i
  · exact iSup_le fun i => le_iSup_of_le i <| le_iSup_of_le (Finset.mem_univ i) le_rfl

/-- A vector that lies in a sup-independent sum, and in the sum of every proper sub-family
obtained by deleting one index, is zero. This is the component form of directness. -/
lemma eq_zero_of_mem_sup_of_forall_erase {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f : ι → Submodule ℝ M} (hs : s.SupIndep f) {x : M}
    (hx : x ∈ s.sup f) (h : ∀ i ∈ s, x ∈ (s.erase i).sup f) : x = 0 := by
  suffices ∀ t : Finset ι, t.SupIndep f → ∀ x : M, x ∈ t.sup f →
      (∀ i ∈ t, x ∈ (t.erase i).sup f) → x = 0 from
    this s hs x hx h
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _ x hx _
    simp only [Finset.sup_empty, Submodule.mem_bot] at hx
    exact hx
  | insert a t ha ih =>
    intro hs x hx h
    have hxS : x ∈ t.sup f := by
      have := h a (Finset.mem_insert_self a t)
      rwa [Finset.erase_insert ha] at this
    have htail : ∀ i ∈ t, x ∈ (t.erase i).sup f := by
      intro i hi
      have hne : a ≠ i := fun heq => ha (heq ▸ hi)
      have hxE : x ∈ (insert a (t.erase i)).sup f := by
        rw [← Finset.erase_insert_of_ne hne]
        exact h i (Finset.mem_insert_of_mem hi)
      rw [Finset.sup_insert] at hxE
      have hdis : Disjoint (f a) (t.sup f) :=
        hs (Finset.subset_insert a t) (Finset.mem_insert_self a t) ha
      have hR : (t.erase i).sup f ≤ t.sup f :=
        Finset.sup_mono (Finset.erase_subset i t)
      have hmod : (f a ⊔ (t.erase i).sup f) ⊓ t.sup f = (t.erase i).sup f := by
        have hassoc := sup_inf_assoc_of_le (f a) hR
        rw [sup_comm] at hassoc
        rw [hassoc, disjoint_iff.mp hdis, sup_bot_eq]
      have hxint : x ∈ (f a ⊔ (t.erase i).sup f) ⊓ t.sup f := ⟨hxE, hxS⟩
      rwa [hmod] at hxint
    exact ih (hs.subset (Finset.subset_insert a t)) x hxS htail

lemma sup_invariant {ι : Type*} [DecidableEq ι] {G : Type*} [Group G]
    (act : G →* (M →ₗ[ℝ] M)) (s : Finset ι) (I : ι → Submodule ℝ M)
    (hstab : ∀ i ∈ s, ∀ σ : G, ∀ v ∈ I i, act σ v ∈ I i)
    (σ : G) {v : M} (hv : v ∈ s.sup I) : act σ v ∈ s.sup I := by
  suffices ∀ t : Finset ι, (∀ i ∈ t, ∀ σ : G, ∀ v ∈ I i, act σ v ∈ I i) →
      ∀ v : M, v ∈ t.sup I → act σ v ∈ t.sup I from
    this s hstab v hv
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _ v hv
    simp only [Finset.sup_empty, Submodule.mem_bot] at hv
    simp [hv]
  | insert a t _ ih =>
    intro hstab v hv
    rw [Finset.sup_insert] at hv ⊢
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := (Submodule.mem_sup).1 hv
    rw [map_add]
    exact Submodule.add_mem_sup
      (hstab a (Finset.mem_insert_self a t) σ v₁ hv₁)
      (ih (fun i hi τ w hw => hstab i (Finset.mem_insert_of_mem hi) τ w hw) v₂ hv₂)

lemma mkQ_comp_subtype_injective {J Q : Submodule ℝ M} (hdis : Disjoint J Q) :
    Function.Injective (Q.mkQ ∘ₗ J.subtype) := by
  intro x y hxy
  have hxy' : Q.mkQ (x : M) = Q.mkQ (y : M) := by
    simpa [LinearMap.comp_apply] using hxy
  have hdiff : (x : M) - y ∈ Q := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hxy', sub_self]
  have hJ : (x : M) - y ∈ J := Submodule.sub_mem _ x.2 y.2
  have : (x : M) - y ∈ J ⊓ Q := ⟨hJ, hdiff⟩
  rw [disjoint_iff.mp hdis, Submodule.mem_bot] at this
  exact Subtype.ext (sub_eq_zero.mp this)

/-- **Schur.** An equivariant linear map from an irreducible module of dimension greater than 4
into a sup-independent sum of `G`-stable 4-dimensional submodules vanishes on that module.
Each component is the quotient by the complementary sum, which is invariant because every
summand is. -/
theorem equivariant_into_four_eq_zero
    {X : Type*} [AddCommGroup X] [Module ℝ X] {G : Type*} [Group G]
    (actX : G →* (X →ₗ[ℝ] X)) (actG : G →* (M →ₗ[ℝ] M))
    {V : Submodule ℝ X}
    (hV : ∀ σ, ∀ v ∈ V, actX σ v ∈ V)
    (hirr : ∀ W : Submodule ℝ X, W ≤ V →
      (∀ σ, ∀ v ∈ W, actX σ v ∈ W) → W = ⊥ ∨ W = V)
    (hdim : 4 < Module.finrank ℝ V)
    (φ : X →ₗ[ℝ] M)
    (heq : ∀ σ, ∀ v ∈ V, φ (actX σ v) = actG σ (φ v))
    {n : ℕ} (I : Fin n → Submodule ℝ M)
    (hI : iSupIndep I)
    (himg : ∀ v ∈ V, φ v ∈ ⨆ i, I i)
    (hrank : ∀ i, Module.finrank ℝ (I i) = 4)
    (hstab : ∀ i, ∀ σ, ∀ v ∈ I i, actG σ v ∈ I i) :
    ∀ v ∈ V, φ v = 0 := by
  have hsup : Finset.univ.SupIndep I := hI.sup_indep_univ
  intro z hz
  have hQ : ∀ i, φ z ∈ (Finset.univ.erase i).sup I := by
    intro i
    let Q : Submodule ℝ M := (Finset.univ.erase i).sup I
    have hdis : Disjoint (I i) Q :=
      hsup (Finset.erase_subset i Finset.univ) (Finset.mem_univ i)
        (Finset.notMem_erase i Finset.univ)
    have hdecomp : I i ⊔ Q = ⨆ j, I j := by
      have hinsert := Finset.sup_insert (f := I) (s := Finset.univ.erase i) (b := i)
      rw [Finset.insert_erase (Finset.mem_univ i), finsetUniv_sup_eq_iSup] at hinsert
      simpa [Q] using hinsert.symm
    have hQstab : ∀ σ, ∀ v ∈ Q, actG σ v ∈ Q := by
      intro σ v hv
      exact sup_invariant actG _ I
        (fun j hj τ w hw => hstab j τ w hw) σ hv
    let ψ : X →ₗ[ℝ] M ⧸ Q := Q.mkQ ∘ₗ φ
    let W : Submodule ℝ X := V ⊓ LinearMap.ker ψ
    have hWle : W ≤ V := inf_le_left
    have hWinv : ∀ σ, ∀ v ∈ W, actX σ v ∈ W := by
      intro σ v hv
      have hvV : v ∈ V := hv.1
      have hvker : ψ v = 0 := by simpa [LinearMap.mem_ker] using hv.2
      refine ⟨hV σ v hvV, ?_⟩
      change ψ (actX σ v) = 0
      rw [LinearMap.comp_apply, heq σ v hvV]
      have hvQ : φ v ∈ Q := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
        simpa [ψ, LinearMap.comp_apply] using hvker
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hQstab σ _ hvQ
    rcases hirr W hWle hWinv with hbot | htop
    · exfalso
      let ψV : V →ₗ[ℝ] M ⧸ Q := ψ ∘ₗ V.subtype
      have hinj : Function.Injective ψV := by
        rw [← LinearMap.ker_eq_bot]
        ext ⟨v, hv⟩
        simp only [LinearMap.mem_ker, Submodule.mem_bot, Subtype.ext_iff]
        constructor
        · intro hψ
          have hvW : v ∈ W := ⟨hv, hψ⟩
          rw [hbot] at hvW
          exact (Submodule.mem_bot _).1 hvW
        · intro hv0
          have hv0' : (⟨v, hv⟩ : V) = 0 := Subtype.ext hv0
          rw [congrArg ψV hv0']
          simp
      have hfr : Module.finrank ℝ (LinearMap.range ψV) = Module.finrank ℝ V :=
        LinearMap.finrank_range_of_inj hinj
      have h4r : Module.finrank ℝ (LinearMap.range (Q.mkQ ∘ₗ (I i).subtype)) = 4 := by
        rw [LinearMap.finrank_range_of_inj (mkQ_comp_subtype_injective hdis), hrank i]
      have hle : LinearMap.range ψV ≤ LinearMap.range (Q.mkQ ∘ₗ (I i).subtype) := by
        intro w hw
        obtain ⟨⟨v, hv⟩, rfl⟩ := LinearMap.mem_range.mp hw
        have hvsum : φ v ∈ I i ⊔ Q := by
          rw [hdecomp]
          exact himg v hv
        have hQbot : Q.map Q.mkQ = ⊥ := by
          ext t
          constructor
          · rintro ⟨u, hu, rfl⟩
            rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact hu
          · intro ht
            rw [Submodule.mem_bot] at ht
            subst ht
            exact ⟨0, Q.zero_mem, map_zero _⟩
        have hmem : Q.mkQ (φ v) ∈ (I i).map Q.mkQ := by
          have : Q.mkQ (φ v) ∈ ((I i) ⊔ Q).map Q.mkQ :=
            Submodule.mem_map_of_mem hvsum
          rwa [Submodule.map_sup, hQbot, sup_bot_eq] at this
        have hrange : (I i).map Q.mkQ = LinearMap.range (Q.mkQ ∘ₗ (I i).subtype) := by
          ext t
          simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
            Submodule.coe_subtype]
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨⟨u, hu⟩, rfl⟩
          · rintro ⟨⟨u, hu⟩, rfl⟩
            exact ⟨u, hu, rfl⟩
        rw [hrange] at hmem
        simpa [ψ, ψV, LinearMap.comp_apply] using hmem
      have : Module.Finite ℝ (LinearMap.range (Q.mkQ ∘ₗ (I i).subtype)) :=
        FiniteDimensional.of_finrank_pos (by rw [h4r]; omega)
      have hlefin : Module.finrank ℝ (LinearMap.range ψV) ≤ 4 := by
        rw [← h4r]
        exact Submodule.finrank_mono hle
      rw [hfr] at hlefin
      omega
    · have hzW : z ∈ W := by
        rw [htop]
        exact hz
      have hψ : ψ z = 0 := by simpa [LinearMap.mem_ker] using hzW.2
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hψ
      exact hψ
  have hx : φ z ∈ Finset.univ.sup I := by
    rw [finsetUniv_sup_eq_iSup]
    exact himg z hz
  exact eq_zero_of_mem_sup_of_forall_erase hsup hx (fun i _ => hQ i)

end Schur

/-! ### Projection onto the derived algebra along the centre -/

section Projection

variable {g : Type*} [NormedAddCommGroup g] [InnerProductSpace ℝ g] [FiniteDimensional ℝ g]

theorem semisimple_isCompl {br : Bracket g} (h : IsEuclidean3Lie br) :
    IsCompl (derivedAlg br) (centreOf br) := by
  have : FiniteDimensional ℝ (↥(derivedAlg br)) := inferInstance
  have : ProperSpace (↥(derivedAlg br)) := FiniteDimensional.proper_real _
  have : CompleteSpace (↥(derivedAlg br)) := inferInstance
  have : (derivedAlg br).HasOrthogonalProjection := inferInstance
  rw [← derived_orthogonal h]
  exact (derivedAlg br).isCompl_orthogonal

/-- Algebraic projection onto the derived algebra along the centre. It agrees with the orthogonal
projection because Lemma 1.2 identifies the centre with the orthogonal, and it commutes with
every automorphism because both summands are characteristic. -/
def semisimpleProj {br : Bracket g} (h : IsEuclidean3Lie br) : g →ₗ[ℝ] g :=
  (derivedAlg br).projection (centreOf br) (semisimple_isCompl h)

lemma semisimpleProj_eq_zero_iff {br : Bracket g} (h : IsEuclidean3Lie br) (x : g) :
    semisimpleProj h x = 0 ↔ x ∈ centreOf br := by
  rw [semisimpleProj]
  exact Submodule.projection_apply_eq_zero_iff _

lemma semisimpleProj_mem {br : Bracket g} (h : IsEuclidean3Lie br) (x : g) :
    semisimpleProj h x ∈ derivedAlg br := by
  rw [semisimpleProj]
  exact Submodule.projection_apply_mem _ x

lemma semisimpleProj_equivariant {br : Bracket g} (h : IsEuclidean3Lie br)
    {G : Type*} [Group G] (act : G →* (g →ₗ[ℝ] g))
    (aut : ∀ σ x y z, act σ (br x y z) = br (act σ x) (act σ y) (act σ z))
    (σ : G) (x : g) :
    semisimpleProj h (act σ x) = act σ (semisimpleProj h x) := by
  have hxS : semisimpleProj h x ∈ derivedAlg br := semisimpleProj_mem h x
  have hxZ : x - semisimpleProj h x ∈ centreOf br := by
    rw [semisimpleProj]
    exact Submodule.sub_projection_mem (semisimple_isCompl h) x
  have hS : act σ (semisimpleProj h x) ∈ derivedAlg br := derived_invariant act aut σ hxS
  have hZ : act σ (x - semisimpleProj h x) ∈ centreOf br := centre_invariant act aut σ hxZ
  have hsplit : act σ x =
      act σ (x - semisimpleProj h x) + act σ (semisimpleProj h x) := by
    rw [← map_add, sub_add_cancel]
  have hπS : semisimpleProj h (act σ (semisimpleProj h x)) =
      act σ (semisimpleProj h x) := by
    rw [semisimpleProj]
    exact (Submodule.projection_eq_self_iff (semisimple_isCompl h) _).2 hS
  have hπZ : semisimpleProj h (act σ (x - semisimpleProj h x)) = 0 := by
    rw [semisimpleProj]
    exact (Submodule.projection_apply_eq_zero_iff (semisimple_isCompl h)).2 hZ
  rw [hsplit, map_add, hπZ, zero_add, hπS]

end Projection

/-! ### Record, closure, no-go -/

section NoGo

variable {G : Type*} [Group G] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {T : Type*}

/-- A record for the ternary no-go: `G` acts linearly, the types are `G`-invariant and
irreducible, one type has dimension greater than 4, and one triple with that type in the first
slot does not vanish. The bracket on the record is not required to be a 3-Lie. -/
structure TernaryRecordModel (G X : Type*) [Group G] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (T : Type*) where
  brX : Bracket X
  act : G →* (X →ₗ[ℝ] X)
  type : T → Submodule ℝ X
  type_invariant : ∀ τ σ, ∀ f ∈ type τ, act σ f ∈ type τ
  type_irreducible : ∀ τ (W : Submodule ℝ X), W ≤ type τ →
    (∀ σ, ∀ f ∈ W, act σ f ∈ W) → W = ⊥ ∨ W = type τ
  high : T
  high_dim : 4 < Module.finrank ℝ (type high)
  /-- One nonvanishing triple with the high type in the first slot. On `C^∞(S³)` this is
  Proposition 2.3 of `TERNARY_S3.md`; the numbers are rechecked in
  `check/s3_ternary_numbers.py` and are not reproved here. -/
  bracketDatum : ∃ f ∈ type high, ∃ g h, brX f g h ≠ 0

/-- Everything in a Euclidean ternary closure family except asymptotic consistency. -/
structure TernaryFamily (M : TernaryRecordModel G X T) (g : ℕ → Type*)
    [∀ N, NormedAddCommGroup (g N)] [∀ N, InnerProductSpace ℝ (g N)]
    [∀ N, FiniteDimensional ℝ (g N)] where
  br : ∀ N, Bracket (g N)
  euclidean : ∀ N, IsEuclidean3Lie (br N)
  act : ∀ N, G →* ((g N) →ₗ[ℝ] g N)
  act_aut : ∀ N σ x y z,
    act N σ (br N x y z) = br N (act N σ x) (act N σ y) (act N σ z)
  p : ∀ N, X →ₗ[ℝ] g N
  equivariant : ∀ N σ f, p N (M.act σ f) = act N σ (p N f)
  surjective : ∀ N, Function.Surjective (p N)
  faithful : ∀ f, Tendsto (fun N => ‖p N f‖) atTop (𝓝 ‖f‖)

/-- A Euclidean ternary closure family: equivariant, surjective, asymptotically consistent on
triples, and `L²`-faithful. Surjectivity is part of the class (text Definition 0.2) and is not
used in `ternary_no_euclidean_closure`. -/
structure TernaryClosure (M : TernaryRecordModel G X T) (g : ℕ → Type*)
    [∀ N, NormedAddCommGroup (g N)] [∀ N, InnerProductSpace ℝ (g N)]
    [∀ N, FiniteDimensional ℝ (g N)] extends TernaryFamily M g where
  consistent : ∀ f g h,
    Tendsto (fun N => ‖p N (M.brX f g h) - br N (p N f) (p N g) (p N h)‖) atTop (𝓝 0)

variable {M : TernaryRecordModel G X T} {g : ℕ → Type*}
  [∀ N, NormedAddCommGroup (g N)] [∀ N, InnerProductSpace ℝ (g N)]
  [∀ N, FiniteDimensional ℝ (g N)]

/-- No Euclidean ternary closure family exists. The projection of the high type into the derived
algebra is an equivariant map into a sum of 4-dimensional modules, hence zero, so the high type
lands in the centre. The bracket of its images vanishes, and consistency then sends the
nonvanishing triple to norm zero. -/
theorem ternary_no_euclidean_closure (F : TernaryClosure M g)
    (hA : ∀ N, A4Classification (F.br N) (F.act N)) : False := by
  obtain ⟨f, hf, g₀, h₀, hne⟩ := M.bracketDatum
  have hbr0 : ∀ N, F.br N (F.p N f) (F.p N g₀) (F.p N h₀) = 0 := by
    intro N
    obtain ⟨n, I, hI, hsum, hrank, hstab⟩ := (hA N).classified
    let φ : X →ₗ[ℝ] g N := semisimpleProj (F.euclidean N) ∘ₗ F.p N
    have hzero : φ f = 0 :=
      equivariant_into_four_eq_zero M.act (F.act N)
        (M.type_invariant M.high) (M.type_irreducible M.high) M.high_dim φ
        (fun σ v _ => by
          simp only [φ, LinearMap.comp_apply]
          rw [F.equivariant, semisimpleProj_equivariant (F.euclidean N) (F.act N) (F.act_aut N)])
        I hI
        (fun v _ => by
          rw [hsum]
          exact semisimpleProj_mem (F.euclidean N) (F.p N v))
        hrank hstab f hf
    have hcentral : F.p N f ∈ centreOf (F.br N) :=
      (semisimpleProj_eq_zero_iff (F.euclidean N) (F.p N f)).1 hzero
    exact br_eq_zero_of_mem_centre (F.euclidean N) hcentral _ _
  have hcons := F.consistent f g₀ h₀
  have hfun : (fun N => ‖F.p N (M.brX f g₀ h₀) -
      F.br N (F.p N f) (F.p N g₀) (F.p N h₀)‖) =
      fun N => ‖F.p N (M.brX f g₀ h₀)‖ := by
    funext N
    rw [hbr0 N, sub_zero]
  rw [hfun] at hcons
  exact hne <| norm_eq_zero.mp <|
    tendsto_nhds_unique (F.faithful (M.brX f g₀ h₀)) hcons

end NoGo

/-! ### A 5-dimensional witness, and an abelian family that is not consistent -/

section Witness

open scoped BigOperators

/-- Signed permutations of `Fin n`: a permutation and a sign on each coordinate. -/
@[ext]
structure SignedPerm (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  sign : Fin n → ℤˣ

variable {n : ℕ}

instance : Mul (SignedPerm n) where
  mul ρ τ := ⟨ρ.perm * τ.perm, fun i => ρ.sign i * τ.sign (ρ.perm.symm i)⟩

instance : One (SignedPerm n) where
  one := ⟨1, fun _ => 1⟩

instance : Inv (SignedPerm n) where
  inv ρ := ⟨ρ.perm⁻¹, fun i => (ρ.sign (ρ.perm i))⁻¹⟩

@[simp] lemma mul_perm (ρ τ : SignedPerm n) : (ρ * τ).perm = ρ.perm * τ.perm := rfl
@[simp] lemma mul_sign (ρ τ : SignedPerm n) (i : Fin n) :
    (ρ * τ).sign i = ρ.sign i * τ.sign (ρ.perm.symm i) := rfl
@[simp] lemma one_perm : (1 : SignedPerm n).perm = 1 := rfl
@[simp] lemma one_sign (i : Fin n) : (1 : SignedPerm n).sign i = 1 := rfl
@[simp] lemma inv_perm (ρ : SignedPerm n) : ρ⁻¹.perm = ρ.perm⁻¹ := rfl
@[simp] lemma inv_sign (ρ : SignedPerm n) (i : Fin n) :
    ρ⁻¹.sign i = (ρ.sign (ρ.perm i))⁻¹ := rfl

lemma perm_mul_symm (σ τ : Equiv.Perm (Fin n)) : (σ * τ).symm = τ.symm * σ.symm :=
  mul_inv_rev σ τ

lemma perm_one_symm : ((1 : Equiv.Perm (Fin n)).symm) = 1 := inv_one

instance : Group (SignedPerm n) :=
  Group.ofLeftAxioms
    (fun a b c => by
      apply SignedPerm.ext
      · simp only [mul_perm, mul_assoc]
      · funext i
        simp only [mul_sign, mul_perm, perm_mul_symm, Equiv.Perm.mul_apply, mul_assoc])
    (fun a => by
      apply SignedPerm.ext
      · simp only [mul_perm, one_perm, one_mul]
      · funext i
        simp only [mul_sign, one_sign, one_perm, perm_one_symm, Equiv.Perm.coe_one,
          id_eq, one_mul])
    (fun a => by
      apply SignedPerm.ext
      · simp only [mul_perm, inv_perm, one_perm, inv_mul_cancel]
      · funext i
        have hsymm : (a.perm⁻¹).symm = a.perm := by
          change a.perm.symm.symm = a.perm
          exact Equiv.symm_symm a.perm
        rw [mul_sign, inv_sign, inv_perm, hsymm, inv_mul_cancel, one_sign])

/-- `(ρ · v)ᵢ = signᵢ · v_{ρ⁻¹ i}`. -/
def toLin (ρ : SignedPerm n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (fun i => ((ρ.sign i : ℤ) : ℝ) * v (ρ.perm.symm i))
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, mul_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] lemma toLin_apply (ρ : SignedPerm n) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    toLin ρ v i = ((ρ.sign i : ℤ) : ℝ) * v (ρ.perm.symm i) := by
  simp [toLin, PiLp.toLp_apply]

def toEnd : SignedPerm n →* (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun := toLin
  map_one' := by
    ext v i
    simp [toLin_apply, one_perm, one_sign, perm_one_symm, Equiv.Perm.coe_one,
      Units.val_one, Int.cast_one]
  map_mul' ρ τ := by
    ext v i
    rw [Module.End.mul_apply]
    simp only [toLin_apply, mul_perm, mul_sign, perm_mul_symm, Equiv.Perm.mul_apply,
      Units.val_mul, Int.cast_mul]
    ring

def flip (j : Fin n) : SignedPerm n where
  perm := 1
  sign i := if i = j then -1 else 1

@[simp] lemma flip_perm (j : Fin n) : (flip j).perm = 1 := rfl
@[simp] lemma flip_sign (j i : Fin n) : (flip j).sign i = if i = j then -1 else 1 := rfl

/-- Average `v` with its sign flip in coordinate `j`, which kills that coordinate. -/
def avgStep (j : Fin n) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 : ℝ)⁻¹ • (v + toLin (flip j) v)

lemma avgStep_apply (j k : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    avgStep j v k = if k = j then 0 else v k := by
  by_cases hk : k = j
  · subst hk
    simp only [avgStep, PiLp.smul_apply, PiLp.add_apply, toLin_apply, flip_perm, flip_sign,
      ite_true, perm_one_symm, Equiv.Perm.coe_one, id_eq, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, smul_eq_mul]
    ring
  · simp only [avgStep, PiLp.smul_apply, PiLp.add_apply, toLin_apply, flip_perm, flip_sign, hk,
      ite_false, perm_one_symm, Equiv.Perm.coe_one, id_eq, Units.val_one, Int.cast_one,
      smul_eq_mul, one_mul]
    ring

def avgAll (js : List (Fin n)) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  js.foldl (fun acc j => avgStep j acc) v

lemma avgAll_apply_of_not_mem {js : List (Fin n)} {k : Fin n} (hk : k ∉ js)
    (v : EuclideanSpace ℝ (Fin n)) : avgAll js v k = v k := by
  induction js generalizing v with
  | nil => simp [avgAll]
  | cons j js ih =>
    have hkjs : k ∉ js := fun h => hk (List.mem_cons_of_mem _ h)
    have hkj : k ≠ j := fun h => hk (h ▸ List.mem_cons_self)
    rw [avgAll, List.foldl_cons, ← avgAll, ih hkjs, avgStep_apply]
    simp [hkj]

lemma avgAll_apply_of_mem {js : List (Fin n)} {k : Fin n} (hk : k ∈ js)
    (v : EuclideanSpace ℝ (Fin n)) : avgAll js v k = 0 := by
  induction js generalizing v with
  | nil => exact absurd hk List.not_mem_nil
  | cons j js ih =>
    rw [avgAll, List.foldl_cons, ← avgAll]
    by_cases hkjs : k ∈ js
    · exact ih hkjs _
    · have hkj : k = j := by
        rcases (List.mem_cons).1 hk with h | h
        · exact h
        · exact absurd h hkjs
      subst hkj
      rw [avgAll_apply_of_not_mem hkjs, avgStep_apply]
      simp

def othersList (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (· ≠ i)

lemma mem_othersList {i k : Fin n} : k ∈ othersList i ↔ k ≠ i := by
  simp only [othersList, List.mem_filter, decide_eq_true_iff]
  refine and_iff_right ?_
  rw [← List.ofFn_id]
  exact List.mem_ofFn.2 ⟨k, rfl⟩

lemma avgStep_mem (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW : ∀ ρ, ∀ v ∈ W, toLin ρ v ∈ W) (j : Fin n) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ W) : avgStep j v ∈ W := by
  unfold avgStep
  exact W.smul_mem _ (W.add_mem hv (hW (flip j) v hv))

lemma avgAll_mem (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW : ∀ ρ, ∀ v ∈ W, toLin ρ v ∈ W) (js : List (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ W) : avgAll js v ∈ W := by
  induction js generalizing v with
  | nil => simpa [avgAll] using hv
  | cons j js ih =>
    rw [avgAll, List.foldl_cons, ← avgAll]
    exact ih (avgStep_mem W hW j hv)

lemma avgAll_others_eq_single (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    avgAll (othersList i) v = v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  by_cases hk : k = i
  · have hnot : k ∉ othersList i := fun h => (mem_othersList.mp h) hk
    rw [hk] at hnot ⊢
    rw [avgAll_apply_of_not_mem hnot]
    simp [EuclideanSpace.single, PiLp.single_eq_same, smul_eq_mul]
  · have hmem : k ∈ othersList i := mem_othersList.mpr hk
    rw [avgAll_apply_of_mem hmem]
    simp [hk, EuclideanSpace.single, smul_eq_mul]

lemma euclidean_sum_single {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  conv_rhs =>
    change (∑ i, x i • EuclideanSpace.single i (1 : ℝ)).ofLp j
    rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq, Finset.mem_univ]

def ofPerm (σ : Equiv.Perm (Fin n)) : SignedPerm n where
  perm := σ
  sign := fun _ => 1

lemma toLin_ofPerm_single (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    toLin (ofPerm σ) (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single (σ i) (1 : ℝ) := by
  ext j
  simp only [toLin_apply, ofPerm, Units.val_one, Int.cast_one, one_mul,
    EuclideanSpace.single, PiLp.single_apply]
  by_cases hj : σ.symm j = i
  · have hj' : j = σ i := (Equiv.symm_apply_eq σ).1 hj
    simp [hj']
  · have hj' : j ≠ σ i := fun h => hj ((Equiv.symm_apply_eq σ).2 h)
    simp [hj, hj']

/-- The signed permutation representation on `ℝⁿ` is irreducible. Sign flips isolate one
coordinate inside any invariant subspace, and permutations move that coordinate to every axis. -/
theorem euclidean_signedPerm_irreducible (n : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW : ∀ ρ, ∀ v ∈ W, toLin ρ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      apply hv0
      ext i
      simp only [PiLp.zero_apply]
      exact h i
    obtain ⟨i, hi⟩ := hex
    have hsingle : EuclideanSpace.single i (1 : ℝ) ∈ W := by
      have hwmem := avgAll_mem W hW (othersList i) hv
      have hw := avgAll_others_eq_single v i
      have : EuclideanSpace.single i 1 = (v i)⁻¹ • avgAll (othersList i) v := by
        rw [hw, smul_smul, inv_mul_cancel₀ hi, one_smul]
      rw [this]
      exact W.smul_mem _ hwmem
    have hbasis : ∀ k, EuclideanSpace.single k (1 : ℝ) ∈ W := by
      intro k
      have hswap := hW (ofPerm (Equiv.swap i k)) _ hsingle
      simpa [toLin_ofPerm_single, Equiv.swap_apply_left] using hswap
    rw [Submodule.eq_top_iff']
    intro x
    rw [euclidean_sum_single x]
    exact W.sum_mem fun k _ => W.smul_mem _ (hbasis k)

abbrev E := EuclideanSpace ℝ (Fin 5)

instance : FiniteDimensional ℝ E :=
  FiniteDimensional.of_finrank_eq_succ (n := 4) (by rw [finrank_euclideanSpace_fin])

/-- Coordinate functional. Defined directly so the witness bracket does not go through
`WithLp.linearEquiv`. -/
@[simps]
def coord (i : Fin 5) : E →ₗ[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [smul_eq_mul, RingHom.id_apply]

/-- A nonzero triple on the first three axes, with value along the fourth. This is not the Nambu
bracket; it only shows that a 5-dimensional irreducible can carry a nonvanishing datum. -/
def witnessBracket : Bracket E :=
  (coord 0).smulRight ((coord 1).smulRight ((coord 2).smulRight (EuclideanSpace.single 3 (1 : ℝ))))

def witnessF : E := EuclideanSpace.single 0 1
def witnessG : E := EuclideanSpace.single 1 1
def witnessH : E := EuclideanSpace.single 2 1

lemma witnessBracket_apply (x y z : E) :
    witnessBracket x y z = (x 0 * y 1 * z 2) • EuclideanSpace.single 3 (1 : ℝ) := by
  simp only [witnessBracket, LinearMap.smulRight_apply, LinearMap.smul_apply, coord_apply,
    smul_smul]

lemma witness_bracket_ne_zero : witnessBracket witnessF witnessG witnessH ≠ 0 := by
  intro h
  have hcoord := congrArg (fun w : E => w 3) h
  simp only [witnessBracket_apply, witnessF, witnessG, witnessH, PiLp.single_eq_same,
    PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hcoord
  ring_nf at hcoord
  exact one_ne_zero hcoord

def witnessModel : TernaryRecordModel (SignedPerm 5) E Unit where
  brX := witnessBracket
  act := toEnd
  type := fun _ => ⊤
  type_invariant := fun _ _ _ _ => Submodule.mem_top
  type_irreducible := fun _ W _ hW => euclidean_signedPerm_irreducible 5 W
    (fun ρ v hv => by simpa [toEnd] using hW ρ v hv)
  high := ()
  high_dim := by
    rw [finrank_top, finrank_euclideanSpace_fin]
    omega
  bracketDatum := ⟨witnessF, Submodule.mem_top, witnessG, witnessH, witness_bracket_ne_zero⟩

/-- The zero bracket on the witness space, with the identity maps from `witnessModel`. Euclidean,
classified, equivariant, surjective and `L²`-faithful. -/
def abelianIdentityFamily : TernaryFamily witnessModel (fun _ : ℕ => E) where
  br := fun _ => 0
  euclidean := fun _ => isEuclidean3Lie_zero
  act := fun _ => toEnd
  act_aut := fun _ _ _ _ _ => by simp
  p := fun _ => LinearMap.id
  equivariant := fun _ _ _ => rfl
  surjective := fun _ x => ⟨x, rfl⟩
  faithful := fun _ => tendsto_const_nhds

theorem abelianIdentityFamily_classified :
    ∀ N, A4Classification (abelianIdentityFamily.br N) (abelianIdentityFamily.act N) :=
  fun _ => a4Classification_zero _

theorem inputs_satisfiable_without_closure :
    (∀ N, A4Classification (abelianIdentityFamily.br N) (abelianIdentityFamily.act N)) ∧
      4 < Module.finrank ℝ (witnessModel.type witnessModel.high) ∧
      ∃ f ∈ witnessModel.type witnessModel.high, ∃ g h, witnessModel.brX f g h ≠ 0 :=
  ⟨abelianIdentityFamily_classified, witnessModel.high_dim, witnessModel.bracketDatum⟩

theorem abelianIdentityFamily_not_consistent :
    ¬ (∀ f g h, Tendsto (fun N : ℕ =>
        ‖abelianIdentityFamily.p N (witnessModel.brX f g h) -
          abelianIdentityFamily.br N (abelianIdentityFamily.p N f)
            (abelianIdentityFamily.p N g) (abelianIdentityFamily.p N h)‖) atTop (𝓝 0)) := by
  intro hcons
  have htend := hcons witnessF witnessG witnessH
  have heq : (fun N : ℕ => ‖abelianIdentityFamily.p N (witnessModel.brX witnessF witnessG witnessH) -
      abelianIdentityFamily.br N (abelianIdentityFamily.p N witnessF)
        (abelianIdentityFamily.p N witnessG) (abelianIdentityFamily.p N witnessH)‖) =
      fun _ : ℕ => ‖witnessBracket witnessF witnessG witnessH‖ := by
    funext N
    congr 1
    simp [abelianIdentityFamily, witnessModel, LinearMap.id_apply]
  rw [heq] at htend
  exact witness_bracket_ne_zero <| norm_eq_zero.mp <|
    (tendsto_nhds_unique htend tendsto_const_nhds).symm

end Witness

end

end Unification.TernaryS3

#print axioms Unification.TernaryS3.derived_orthogonal
#print axioms Unification.TernaryS3.derivedAlg_ideal
#print axioms Unification.TernaryS3.br_eq_zero_of_mem_centre
#print axioms Unification.TernaryS3.centre_invariant
#print axioms Unification.TernaryS3.derived_invariant
#print axioms Unification.TernaryS3.a4Classification_zero
#print axioms Unification.TernaryS3.monoidHom_eq_one_of_pow_card
#print axioms Unification.TernaryS3.eq_zero_of_mem_sup_of_forall_erase
#print axioms Unification.TernaryS3.equivariant_into_four_eq_zero
#print axioms Unification.TernaryS3.semisimple_isCompl
#print axioms Unification.TernaryS3.semisimpleProj_equivariant
#print axioms Unification.TernaryS3.ternary_no_euclidean_closure
#print axioms Unification.TernaryS3.euclidean_signedPerm_irreducible
#print axioms Unification.TernaryS3.inputs_satisfiable_without_closure
#print axioms Unification.TernaryS3.abelianIdentityFamily_not_consistent

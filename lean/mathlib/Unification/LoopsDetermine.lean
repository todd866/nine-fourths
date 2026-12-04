import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.SimpleModule.Isotypic
import Unification.Quantum.Records

/-!
# Loop records determine a semisimple whole

Word traces classify finite semisimple complex matrix actions up to simultaneous similarity.
This includes the diagonal clock changes of `Clocks` as changes of coordinates. The conjugating
map can be a general invertible change of basis.

The corollary uses evaluations of `Quantum.wordTrace`. Every such polynomial has closed-loop
support by `Quantum.wordTrace_is_loop_sum`.

Semisimplicity is essential. For one label, the zero matrix and a nonzero nilpotent matrix
give identical word traces, including the empty word, but lie in different similarity classes.
-/

namespace Unification.LoopsDetermine

open LinearMap Module Submodule

section BrauerNesbitt

universe u

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
variable {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [Module K M] [Module K N] [IsScalarTower K R M] [IsScalarTower K R N]

private theorem trace_smul_eq_of_equiv (e : M ≃ₗ[R] N) (r : R) :
    trace K M (Algebra.lsmul K K M r) = trace K N (Algebra.lsmul K K N r) := by
  have he : (e.restrictScalars K).conj (Algebra.lsmul K K M r) = Algebra.lsmul K K N r := by
    ext x
    change e (r • e.symm x) = r • x
    rw [map_smul, e.apply_symm_apply]
  rw [← he, trace_conj']

private theorem trace_smul_eq_add_of_isCompl [FiniteDimensional K M]
    {S T : Submodule R M} (h : IsCompl S T) (r : R) :
    trace K M (Algebra.lsmul K K M r) =
      trace K S (Algebra.lsmul K K S r) + trace K T (Algebra.lsmul K K T r) := by
  rw [trace_smul_eq_of_equiv (S.prodEquivOfIsCompl T h).symm r]
  have : FiniteDimensional K S :=
    Module.Finite.of_injective (S.subtype.restrictScalars K) S.subtype_injective
  have : FiniteDimensional K T :=
    Module.Finite.of_injective (T.subtype.restrictScalars K) T.subtype_injective
  exact trace_prodMap' (Algebra.lsmul K K S r) (Algebra.lsmul K K T r)

variable [IsSemisimpleModule R M] [IsSemisimpleModule R N]

private theorem semisimple_prod : IsSemisimpleModule R (M × N) := by
  let p : Bool → Submodule R (M × N) :=
    fun b => if b then range (inl R M N) else range (inr R M N)
  apply isSemisimpleModule_of_isSemisimpleModule_submodule' (p := p)
  · intro b
    cases b
    · exact IsSemisimpleModule.range (inr R M N)
    · exact IsSemisimpleModule.range (inl R M N)
  · rw [iSup_bool_eq]
    apply top_unique
    rintro ⟨x, y⟩ _
    exact mem_sup.mpr ⟨(x, 0), ⟨x, rfl⟩, (0, y), ⟨y, rfl⟩, by simp⟩

/-- The projection onto an isotypic component, along all other components, is an algebra action. -/
private theorem exists_smul_eq_isotypicProjection [FiniteDimensional K M]
    {C : Submodule R M} (hC : C ∈ isotypicComponents R M) :
    ∃ r : R, (∀ x : M, r • x ∈ C) ∧ ∀ x ∈ C, r • x = x := by
  classical
  let others := isotypicComponents R M \ {C}
  let D := sSup others
  have hCD : IsCompl C D := by
    refine ⟨(sSupIndep_isotypicComponents R M).disjoint_sSup hC Set.sdiff_subset (by simp [others]),
      codisjoint_iff.mpr ?_⟩
    rw [show C ⊔ D = sSup (insert C others) from sSup_insert.symm]
    rw [show insert C others = isotypicComponents R M from by simp [others, hC]]
    exact sSup_isotypicComponents R M
  have hD : D.IsFullyInvariant :=
    (fullyInvariantSubmodule R M).sSupClosed fun _ hm => .of_mem_isotypicComponents hm.1
  let p := C.projection D hCD
  let f : End (End R M) M :=
    { p.toAddHom with
      map_smul' := fun g x => by
        change p (g x) = g (p x)
        obtain ⟨y, z, rfl, _⟩ := existsUnique_add_of_isCompl hCD x
        have hgy : g y ∈ C := Submodule.IsFullyInvariant.of_mem_isotypicComponents hC g y.property
        have hgz : g z ∈ D := hD g z.property
        simp only [map_add, p, projection_apply_left hCD y, projection_apply_right hCD z,
          projection_apply_left hCD (⟨g y, hgy⟩ : C),
          projection_apply_right hCD (⟨g z, hgz⟩ : D), add_zero] }
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := M)
  obtain ⟨r, hr⟩ := jacobson_density f s
  have hp (x : M) : p x = r • x :=
    LinearMap.eqOn_span (f := p.restrictScalars K) (g := Algebra.lsmul K K M r)
      (fun y hy => hr y hy) (hs.symm ▸ Submodule.mem_top)
  exact ⟨r, fun x => hp x ▸ projection_apply_mem hCD x,
    fun x hx => (hp x).symm.trans (projection_apply_left hCD (⟨x, hx⟩ : C))⟩

variable [CharZero K]

/-- A simple summand of the first module must occur in the second when their traces agree. -/
private theorem exists_matching_simple [FiniteDimensional K M] [FiniteDimensional K N]
    (h : ∀ r : R, trace K M (Algebra.lsmul K K M r) = trace K N (Algebra.lsmul K K N r))
    (S : Submodule R M) [IsSimpleModule R S] :
    ∃ T : Submodule R N, Nonempty (S ≃ₗ[R] T) := by
  let : IsSemisimpleModule R (M × N) := semisimple_prod
  let C := isotypicComponent R (M × N) S
  have hC : C ∈ isotypicComponents R (M × N) := by
    let e := S.equivMapOfInjective (inl R M N) inl_injective
    exact ⟨_, IsSimpleModule.congr e.symm, e.isotypicComponent_eq⟩
  obtain ⟨r, hr, hrC⟩ := exists_smul_eq_isotypicProjection (K := K) hC
  by_contra! hnone
  have hbot : isotypicComponent R N S = ⊥ := by
    rw [isotypicComponent, show {T : Submodule R N | Nonempty (T ≃ₗ[R] S)} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun T ⟨e⟩ => (hnone T).false e.symm, sSup_empty]
  have hzero : Algebra.lsmul K K N r = 0 := by
    ext y
    have hy := LinearMap.le_comap_isotypicComponent S (snd R M N) (hr (0, y))
    rw [hbot] at hy
    simpa using hy
  have hId : IsIdempotentElem (Algebra.lsmul K K M r) := by
    ext x
    exact congrArg Prod.fst (hrC (r • (x, (0 : N))) (hr (x, 0)))
  have hzeroM : Algebra.lsmul K K M r = 0 :=
    hId.trace_eq_zero_iff.mp (by rw [h r, hzero, map_zero])
  have := IsSimpleModule.nontrivial R S
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  have hxC : ((x : M), (0 : N)) ∈ C :=
    S.map_le_isotypicComponent (inl R M N) (mem_map_of_mem x.property)
  have hxM : r • (x : M) = x := congrArg Prod.fst (hrC _ hxC)
  have hx0 : r • (x : M) = 0 := LinearMap.congr_fun hzeroM x
  exact hx (Subtype.ext (hxM.symm.trans hx0))

/-- Brauer–Nesbitt for finite-dimensional semisimple modules in characteristic zero. -/
private theorem nonempty_equiv_of_trace_smul_eq [FiniteDimensional K M] [FiniteDimensional K N]
    (h : ∀ r : R, trace K M (Algebra.lsmul K K M r) = trace K N (Algebra.lsmul K K N r))
    (n : ℕ) (hn : finrank K M = n) : Nonempty (M ≃ₗ[R] N) := by
  induction n using Nat.strong_induction_on generalizing M N with
  | ind n ih =>
    by_cases hM : Nontrivial M
    · obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule R M
      obtain ⟨T, ⟨e⟩⟩ := exists_matching_simple h S
      obtain ⟨S', hS'⟩ := exists_isCompl S
      obtain ⟨T', hT'⟩ := exists_isCompl T
      have : FiniteDimensional K S :=
        Module.Finite.of_injective (S.subtype.restrictScalars K) S.subtype_injective
      have : FiniteDimensional K S' :=
        Module.Finite.of_injective (S'.subtype.restrictScalars K) S'.subtype_injective
      have : FiniteDimensional K T' :=
        Module.Finite.of_injective (T'.subtype.restrictScalars K) T'.subtype_injective
      have hsmall : finrank K S' < n := by
        have hpos : 0 < finrank K S := Module.finrank_pos_iff.mpr (IsSimpleModule.nontrivial R S)
        have hd := (S.prodEquivOfIsCompl S' hS').restrictScalars K |>.finrank_eq
        rw [Module.finrank_prod, hn] at hd
        omega
      have hrest (r : R) :
          trace K S' (Algebra.lsmul K K S' r) = trace K T' (Algebra.lsmul K K T' r) := by
        have hr := h r
        rw [trace_smul_eq_add_of_isCompl hS', trace_smul_eq_add_of_isCompl hT',
          trace_smul_eq_of_equiv e r] at hr
        exact add_left_cancel hr
      obtain ⟨e'⟩ := ih _ hsmall hrest rfl
      exact ⟨(S.prodEquivOfIsCompl S' hS').symm.trans
        ((e.prodCongr e').trans (T.prodEquivOfIsCompl T' hT'))⟩
    · have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hM
      have hd := h 1
      simp only [map_one, trace_one, Nat.cast_inj] at hd
      have : Subsingleton N := (Module.finrank_eq_zero_iff_of_free K N).mp
        (hd.symm.trans Module.finrank_zero_of_subsingleton)
      exact ⟨LinearEquiv.ofSubsingleton M N⟩

end BrauerNesbitt

open Matrix
open scoped MonoidAlgebra

variable {L V : Type*} [Fintype V] [DecidableEq V]

/-- The free monoid acts by ordered products of the labelled matrices. -/
noncomputable def wordRepresentation (A : L → Matrix V V ℂ) :
    Representation ℂ (FreeMonoid L) (V → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (FreeMonoid.lift A)

/-- Semisimplicity of the induced module over `ℂ[FreeMonoid L]`. -/
def SemisimpleWordAction (A : L → Matrix V V ℂ) : Prop :=
  IsSemisimpleModule (MonoidAlgebra ℂ (FreeMonoid L)) (wordRepresentation A).asModule

private theorem trace_word_action (A : L → Matrix V V ℂ) (w : FreeMonoid L) :
    let ρ := wordRepresentation A
    trace ℂ ρ.asModule (Algebra.lsmul ℂ ℂ ρ.asModule (MonoidAlgebra.of ℂ _ w)) =
      ((w.toList.map A).prod).trace := by
  let ρ := wordRepresentation A
  let g := Algebra.lsmul ℂ ℂ ρ.asModule (MonoidAlgebra.of ℂ _ w)
  have he : ρ.asModuleEquiv.conj g = ρ w := by
    apply LinearMap.ext
    intro x
    change ρ.asModuleEquiv (MonoidAlgebra.of ℂ _ w • ρ.asModuleEquiv.symm x) = _
    rw [ρ.asModuleEquiv_map_smul, Representation.asAlgebraHom_of, LinearEquiv.apply_symm_apply]
  change trace ℂ ρ.asModule g = _
  rw [← trace_conj' g ρ.asModuleEquiv, he]
  change trace ℂ (V → ℂ) (Matrix.toLinAlgEquiv' (FreeMonoid.lift A w)) = _
  rw [FreeMonoid.lift_apply]
  exact Matrix.trace_toLin'_eq _

/-- Equality of every word trace implies simultaneous similarity of semisimple actions. -/
theorem exists_conj_of_wordTrace_eq (A B : L → Matrix V V ℂ)
    (hA : SemisimpleWordAction A) (hB : SemisimpleWordAction B)
    (h : ∀ w : List L, ((w.map A).prod).trace = ((w.map B).prod).trace) :
    ∃ P : (Matrix V V ℂ)ˣ, ∀ l, B l = (P : Matrix V V ℂ) * A l * (↑(P⁻¹) : Matrix V V ℂ) := by
  let ρA := wordRepresentation A
  let ρB := wordRepresentation B
  have : IsSemisimpleModule (MonoidAlgebra ℂ (FreeMonoid L)) ρA.asModule := hA
  have : IsSemisimpleModule (MonoidAlgebra ℂ (FreeMonoid L)) ρB.asModule := hB
  have htrace (r : MonoidAlgebra ℂ (FreeMonoid L)) :
      trace ℂ ρA.asModule (Algebra.lsmul ℂ ℂ ρA.asModule r) =
        trace ℂ ρB.asModule (Algebra.lsmul ℂ ℂ ρB.asModule r) := by
    induction r using MonoidAlgebra.induction_on with
    | of w => exact (trace_word_action A w).trans ((h w.toList).trans (trace_word_action B w).symm)
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul c x hx => simp only [map_smul, hx]
  obtain ⟨e⟩ := nonempty_equiv_of_trace_smul_eq htrace _ rfl
  let E := ρA.asModuleEquiv.symm.trans ((e.restrictScalars ℂ).trans ρB.asModuleEquiv)
  let P := Units.mapEquiv Matrix.toLinAlgEquiv'.symm.toMulEquiv
    (LinearMap.GeneralLinearGroup.ofLinearEquiv E)
  refine ⟨P, fun l => (Units.eq_mul_inv_iff_mul_eq P).mpr ?_⟩
  apply Matrix.toLinAlgEquiv'.injective
  have hP : Matrix.toLinAlgEquiv' (P : Matrix V V ℂ) = E.toLinearMap :=
    Matrix.toLinAlgEquiv'.apply_symm_apply _
  rw [map_mul, map_mul, hP]
  have hInter (x : V → ℂ) :
      E (ρA (FreeMonoid.of l) x) = ρB (FreeMonoid.of l) (E x) := by
    change ρB.asModuleEquiv (e (ρA.asModuleEquiv.symm (ρA (FreeMonoid.of l) x))) =
      ρB (FreeMonoid.of l) (ρB.asModuleEquiv (e (ρA.asModuleEquiv.symm x)))
    rw [ρA.asModuleEquiv_symm_map_rho, map_smul, ρB.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_of]
  apply LinearMap.ext
  intro x
  have evalGenerator (A : L → Matrix V V ℂ) :
      wordRepresentation A (FreeMonoid.of l) = Matrix.toLinAlgEquiv' (A l) := by
    simp [wordRepresentation, FreeMonoid.lift_eval_of]
  change (Matrix.toLinAlgEquiv' (B l)) (E x) = E ((Matrix.toLinAlgEquiv' (A l)) x)
  have hx := hInter x
  change E (wordRepresentation A (FreeMonoid.of l) x) =
    wordRepresentation B (FreeMonoid.of l) (E x) at hx
  rw [evalGenerator A, evalGenerator B] at hx
  exact hx.symm

/-- Loop records of a semisimple whole determine it up to a change of clock and basis. Together with
`clockRecord_iff_closedLoops` (a record can hold only loops), the loops are exactly what a clock-free
record holds and all that is needed to recover the whole up to conjugation. -/
theorem loopRecords_determine_up_to_conjugacy (A B : L → Matrix V V ℂ)
    (hA : SemisimpleWordAction A) (hB : SemisimpleWordAction B)
    (h : ∀ w : List L,
      MvPolynomial.eval (fun (l, i, j) => A l i j) (Quantum.wordTrace w) =
        MvPolynomial.eval (fun (l, i, j) => B l i j) (Quantum.wordTrace w)) :
    ∃ P : (Matrix V V ℂ)ˣ, ∀ l, B l = (P : Matrix V V ℂ) * A l * (↑(P⁻¹) : Matrix V V ℂ) := by
  apply exists_conj_of_wordTrace_eq A B hA hB
  intro w
  have matrixOf (C : L → Matrix V V ℂ) (l : L) :
      Matrix.of (fun i j => C l i j) = C l := by
    ext i j
    rfl
  simpa only [Quantum.eval_wordTrace, matrixOf] using h w

end Unification.LoopsDetermine

#print axioms Unification.LoopsDetermine.trace_smul_eq_of_equiv
#print axioms Unification.LoopsDetermine.trace_smul_eq_add_of_isCompl
#print axioms Unification.LoopsDetermine.semisimple_prod
#print axioms Unification.LoopsDetermine.exists_smul_eq_isotypicProjection
#print axioms Unification.LoopsDetermine.exists_matching_simple
#print axioms Unification.LoopsDetermine.nonempty_equiv_of_trace_smul_eq
#print axioms Unification.LoopsDetermine.trace_word_action
#print axioms Unification.LoopsDetermine.exists_conj_of_wordTrace_eq
#print axioms Unification.LoopsDetermine.loopRecords_determine_up_to_conjugacy

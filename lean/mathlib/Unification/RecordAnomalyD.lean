import Unification.RecordAnomaly
import Mathlib.Analysis.Real.Sqrt

/-!
# Vortex stretching on a record domain of every dimension `d`

The field is written on a `d`-dimensional domain. For `d ≥ 3` the six-mode witness of
`Unification.RecordAnomaly` embeds into the first three coordinates, and the inviscid
enstrophy production is unchanged (`2`). A field whose wavevectors and velocities lie in a
common 2-plane has zero vortex stretching.
-/

namespace Unification.RecordAnomalyD

open Finset
open scoped BigOperators

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Fourier truncation on a `d`-dimensional record domain -/

abbrev WaveVecD (d : ℕ) := Fin d → ℤ

abbrev VecD (d : ℕ) := Fin d → ℂ

def cDot {d : ℕ} (u v : VecD d) : ℂ := ∑ j : Fin d, u j * v j

def kDot {d : ℕ} (k : WaveVecD d) (v : VecD d) : ℂ := ∑ j : Fin d, (k j : ℂ) * v j

def waveNormSq {d : ℕ} (k : WaveVecD d) : ℤ := ∑ j : Fin d, k j * k j

def vecConj {d : ℕ} (v : VecD d) : VecD d := fun j => starRingEnd ℂ (v j)

def realDot {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ j : Fin d, x j * y j

def reVec {d : ℕ} (v : VecD d) : Fin d → ℝ := fun i => (v i).re

def imVec {d : ℕ} (v : VecD d) : Fin d → ℝ := fun i => (v i).im

def leray {d : ℕ} (k : WaveVecD d) (v : VecD d) : VecD d :=
  fun j => v j - (kDot k v / (waveNormSq k : ℂ)) * (k j : ℂ)

/-- A finite set of wavevectors on a `d`-dimensional record domain, closed under `k ↦ -k`. -/
structure TruncD (d : ℕ) where
  K : Finset (WaveVecD d)
  neg_mem : ∀ {k : WaveVecD d}, k ∈ K → -k ∈ K

def TruncD.neg {d : ℕ} (T : TruncD d) (k : T.K) : T.K :=
  ⟨-k.1, T.neg_mem k.2⟩

@[simp] lemma TruncD.neg_val {d : ℕ} (T : TruncD d) (k : T.K) : (T.neg k).1 = -k.1 := rfl

@[simp] lemma TruncD.neg_neg {d : ℕ} (T : TruncD d) (k : T.K) : T.neg (T.neg k) = k := by
  apply Subtype.ext
  simp [TruncD.neg]

def TruncD.negEquiv {d : ℕ} (T : TruncD d) : T.K ≃ T.K where
  toFun := T.neg
  invFun := T.neg
  left_inv := T.neg_neg
  right_inv := T.neg_neg

abbrev ModeField {d : ℕ} (T : TruncD d) := T.K → VecD d

def IsIncomp {d : ℕ} (T : TruncD d) (u : ModeField T) : Prop :=
  ∀ k : T.K, kDot k.1 (u k) = 0

def IsReal {d : ℕ} (T : TruncD d) (u : ModeField T) : Prop :=
  ∀ k : T.K, u (T.neg k) = vecConj (u k)

def advectRaw {d : ℕ} (T : TruncD d) (a b : ModeField T) (k : T.K) : VecD d :=
  ∑ p : T.K, ∑ q : T.K,
    if p.1 + q.1 = k.1 then (Complex.I * kDot q.1 (a p)) • b q else 0

def navierQuad {d : ℕ} (T : TruncD d) (a b : ModeField T) (k : T.K) : VecD d :=
  leray k.1 (advectRaw T a b k)

/-- Navier–Stokes trilinear form of a field written on a `d`-dimensional record domain. -/
def triForm {d : ℕ} (T : TruncD d) (a b c : ModeField T) : ℂ :=
  ∑ k : T.K, cDot (vecConj (c k)) (navierQuad T a b k)

def closedTriads {d : ℕ} (T : TruncD d) : Finset (T.K × T.K × T.K) :=
  Finset.univ.filter (fun t => t.1.1 + t.2.1.1 + t.2.2.1 = 0)

def negLaplacianMode {d : ℕ} (T : TruncD d) (u : ModeField T) (k : T.K) : VecD d :=
  (waveNormSq k.1 : ℂ) • u k

/-- Inviscid enstrophy production of a field written on a `d`-dimensional record domain. -/
def enstrophyProduction {d : ℕ} (T : TruncD d) (u : ModeField T) : ℝ :=
  -(triForm T u u (negLaplacianMode T u)).re

/-- Vortex-stretching power of a field written on a `d`-dimensional record domain:
the inviscid enstrophy production of the Galerkin nonlinearity. -/
def vortexStretching {d : ℕ} (T : TruncD d) (u : ModeField T) : ℝ :=
  enstrophyProduction T u

/-! ## Vector algebra -/

private lemma cDot_comm {d : ℕ} (u v : VecD d) : cDot u v = cDot v u := by
  unfold cDot
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma cDot_add_right {d : ℕ} (u v₁ v₂ : VecD d) :
    cDot u (v₁ + v₂) = cDot u v₁ + cDot u v₂ := by
  simp [cDot, mul_add, Finset.sum_add_distrib]

private lemma cDot_smul_right {d : ℕ} (α : ℂ) (u v : VecD d) :
    cDot u (α • v) = α * cDot u v := by
  unfold cDot
  simp [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma cDot_zero_left {d : ℕ} (v : VecD d) : cDot 0 v = 0 := by simp [cDot]

private lemma cDot_zero_right {d : ℕ} (u : VecD d) : cDot u 0 = 0 := by simp [cDot]

private lemma cDot_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (u : VecD d) (f : ι → VecD d) :
    cDot u (∑ i ∈ s, f i) = ∑ i ∈ s, cDot u (f i) := by
  unfold cDot
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma kDot_zero_left {d : ℕ} (v : VecD d) : kDot 0 v = 0 := by simp [kDot]

private lemma kDot_zero_right {d : ℕ} (k : WaveVecD d) : kDot k 0 = 0 := by simp [kDot]

private lemma kDot_neg {d : ℕ} (k : WaveVecD d) (v : VecD d) : kDot (-k) v = -kDot k v := by
  simp [kDot, Finset.sum_neg_distrib]

private lemma kDot_smul {d : ℕ} (k : WaveVecD d) (α : ℂ) (v : VecD d) :
    kDot k (α • v) = α * kDot k v := by
  unfold kDot
  simp [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma waveNormSq_neg {d : ℕ} (k : WaveVecD d) : waveNormSq (-k) = waveNormSq k := by
  simp [waveNormSq]

private lemma vecConj_vecConj {d : ℕ} (v : VecD d) : vecConj (vecConj v) = v := by
  ext j; simp [vecConj]

private lemma vecConj_int_smul {d : ℕ} (n : ℤ) (v : VecD d) :
    vecConj ((n : ℂ) • v) = (n : ℂ) • vecConj v := by
  ext j
  simp only [vecConj, Pi.smul_apply, smul_eq_mul, map_mul, map_intCast]

private lemma leray_zero {d : ℕ} (k : WaveVecD d) : leray k 0 = 0 := by
  ext j; simp [leray, kDot_zero_right]

private lemma kDot_add_right {d : ℕ} (k : WaveVecD d) (u v : VecD d) :
    kDot k (u + v) = kDot k u + kDot k v := by
  simp [kDot, mul_add, Finset.sum_add_distrib]

private lemma leray_add {d : ℕ} (k : WaveVecD d) (u v : VecD d) :
    leray k (u + v) = leray k u + leray k v := by
  ext j
  simp only [leray, Pi.add_apply, kDot_add_right]
  ring

private lemma leray_smul {d : ℕ} (k : WaveVecD d) (α : ℂ) (v : VecD d) :
    leray k (α • v) = α • leray k v := by
  ext j
  simp only [leray, Pi.smul_apply, smul_eq_mul, kDot_smul]
  ring

private lemma leray_sum {d : ℕ} {ι : Type*} (s : Finset ι) (k : WaveVecD d) (f : ι → VecD d) :
    leray k (∑ i ∈ s, f i) = ∑ i ∈ s, leray k (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [leray_zero]
  | cons a s ha ih => simp [Finset.sum_insert ha, leray_add, ih]

private lemma leray_neg {d : ℕ} (k : WaveVecD d) (v : VecD d) : leray (-k) v = leray k v := by
  ext j
  simp only [leray, kDot_neg, waveNormSq_neg, Pi.neg_apply, Int.cast_neg]
  ring

private lemma cDot_leray_of_incomp {d : ℕ} {k : WaveVecD d} {c : VecD d}
    (hc : kDot k c = 0) (v : VecD d) : cDot c (leray k v) = cDot c v := by
  calc
    cDot c (leray k v)
      = ∑ j : Fin d, (c j * v j - (kDot k v / (waveNormSq k : ℂ)) * ((k j : ℂ) * c j)) := by
          unfold cDot leray
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = cDot c v - (kDot k v / (waveNormSq k : ℂ)) * kDot k c := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          unfold cDot kDot
          rfl
    _ = cDot c v := by rw [hc, mul_zero, sub_zero]

private lemma triForm_eq_triad_sum {d : ℕ} (T : TruncD d) (a b c : ModeField T) :
    triForm T a b c =
      ∑ t ∈ closedTriads T,
        Complex.I * kDot t.2.1.1 (a t.1) *
          cDot (vecConj (c (T.neg t.2.2))) (leray t.2.2.1 (b t.2.1)) := by
  unfold triForm closedTriads
  rw [← Equiv.sum_comp T.negEquiv]
  have hstep :
      (∑ r : T.K, cDot (vecConj (c (T.neg r))) (navierQuad T a b (T.neg r))) =
        ∑ p : T.K, ∑ q : T.K, ∑ r : T.K,
          if p.1 + q.1 + r.1 = 0 then
            Complex.I * kDot q.1 (a p) *
              cDot (vecConj (c (T.neg r))) (leray r.1 (b q))
          else 0 := by
    trans (∑ r : T.K, ∑ p : T.K, ∑ q : T.K,
        if p.1 + q.1 + r.1 = 0 then
          Complex.I * kDot q.1 (a p) *
            cDot (vecConj (c (T.neg r))) (leray r.1 (b q))
        else 0)
    · refine Finset.sum_congr rfl fun r _ => ?_
      unfold navierQuad advectRaw
      rw [TruncD.neg_val, leray_neg, leray_sum, cDot_sum_right]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [leray_sum, cDot_sum_right]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hiff : (p.1 + q.1 = -r.1) ↔ (p.1 + q.1 + r.1 = 0) := by
        constructor <;> intro h
        · rw [h, neg_add_cancel]
        · exact eq_neg_of_add_eq_zero_left h
      by_cases h : p.1 + q.1 + r.1 = 0
      · simp only [hiff.mpr h, neg_add_cancel, ↓reduceIte, leray_smul, cDot_smul_right]
      · simp only [h, mt hiff.mp h, ↓reduceIte, leray_zero, cDot_zero_right]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  dsimp only [TruncD.negEquiv, Equiv.coe_fn_mk]
  rw [hstep, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]

private lemma triForm_eq_triad_sum_of_solenoidal_real {d : ℕ} (T : TruncD d) (a b : ModeField T)
    {c : ModeField T} (hcI : IsIncomp T c) (hcR : IsReal T c) :
    triForm T a b c =
      ∑ t ∈ closedTriads T,
        Complex.I * kDot t.2.1.1 (a t.1) * cDot (b t.2.1) (c t.2.2) := by
  rw [triForm_eq_triad_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcr : vecConj (c (T.neg t.2.2)) = c t.2.2 := by
    rw [hcR t.2.2, vecConj_vecConj]
  rw [hcr, cDot_leray_of_incomp (hcI t.2.2), cDot_comm]

private lemma negLaplacianMode_isIncomp {d : ℕ} (T : TruncD d) {u : ModeField T}
    (huI : IsIncomp T u) : IsIncomp T (negLaplacianMode T u) := by
  intro k
  simp [negLaplacianMode, kDot_smul, huI k]

private lemma negLaplacianMode_isReal {d : ℕ} (T : TruncD d) {u : ModeField T}
    (huR : IsReal T u) : IsReal T (negLaplacianMode T u) := by
  intro k
  simp only [negLaplacianMode, TruncD.neg_val, waveNormSq_neg, huR k, vecConj_int_smul]

/-! ## Embedding the six-mode witness into the first three coordinates -/

def finInclude {d : ℕ} (hd : 3 ≤ d) (j : Fin 3) : Fin d :=
  ⟨j.1, Nat.lt_of_lt_of_le j.isLt hd⟩

/-- Pad a three-coordinate wavevector by zeroes on the remaining axes of the record domain. -/
def embedWave {d : ℕ} (hd : 3 ≤ d) (k : Triads.WaveVec) : WaveVecD d :=
  fun i => if h : (i : ℕ) < 3 then k ⟨i.1, h⟩ else 0

/-- Pad a three-coordinate velocity by zeroes on the remaining axes of the record domain. -/
def embedVec {d : ℕ} (hd : 3 ≤ d) (v : Triads.Vec3C) : VecD d :=
  fun i => if h : (i : ℕ) < 3 then v ⟨i.1, h⟩ else 0

def projectWave {d : ℕ} (hd : 3 ≤ d) (k : WaveVecD d) : Triads.WaveVec :=
  fun j => k (finInclude hd j)

private lemma finInclude_mk {d : ℕ} (hd : 3 ≤ d) (i : Fin d) (hi : (i : ℕ) < 3) :
    finInclude hd ⟨i.1, hi⟩ = i := by
  ext
  simp [finInclude]

private lemma sum_first3 {d : ℕ} (hd : 3 ≤ d) {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    (∑ i : Fin d, if h : (i : ℕ) < 3 then f ⟨i.1, h⟩ else (0 : β)) = ∑ j : Fin 3, f j := by
  have hrep : ∀ i : Fin d,
      (if h : (i : ℕ) < 3 then f ⟨i.1, h⟩ else (0 : β)) =
        ∑ j : Fin 3, if finInclude hd j = i then f j else (0 : β) := by
    intro i
    by_cases hi : (i : ℕ) < 3
    · simp only [hi, dite_true]
      rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin 3)]
      · simp [finInclude_mk hd i hi]
      · intro j _ hne
        have hji : finInclude hd j ≠ i := by
          intro heq
          apply hne
          exact Fin.ext (by simpa [finInclude] using congrArg Fin.val heq)
        simp [hji]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨i.1, hi⟩ : Fin 3)) hmem
    · simp only [hi, dite_false]
      suffices (∑ j : Fin 3, if finInclude hd j = i then f j else (0 : β)) = 0 by
        simpa using this.symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hji : finInclude hd j ≠ i := by
        intro heq
        apply hi
        have hv : (j : ℕ) = (i : ℕ) := by simpa [finInclude] using congrArg Fin.val heq
        rw [← hv]
        exact j.isLt
      rw [ite_eq_right hji]
  rw [show (∑ i : Fin d, if h : (i : ℕ) < 3 then f ⟨i.1, h⟩ else (0 : β)) =
      ∑ i : Fin d, ∑ j : Fin 3, if finInclude hd j = i then f j else (0 : β) by
    refine Finset.sum_congr rfl fun i _ => hrep i]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (finInclude hd j)]
  · simp [finInclude]
  · intro i _ hne
    rw [ite_eq_right (Ne.symm hne)]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma embedWave_inj {d : ℕ} (hd : 3 ≤ d) : Function.Injective (embedWave hd) := by
  intro a b h
  ext j
  have hlt : ((finInclude hd j) : ℕ) < 3 := j.isLt
  have ha : embedWave hd a (finInclude hd j) = a j := by
    unfold embedWave
    rw [dite_eq_left hlt]
    simp [finInclude]
  have hb : embedWave hd b (finInclude hd j) = b j := by
    unfold embedWave
    rw [dite_eq_left hlt]
    simp [finInclude]
  rw [← ha, ← hb]
  exact congr_fun h (finInclude hd j)

private lemma embedWave_zero {d : ℕ} (hd : 3 ≤ d) : embedWave hd 0 = 0 := by
  ext i; simp [embedWave]

private lemma embedWave_eq_zero_iff {d : ℕ} (hd : 3 ≤ d) (k : Triads.WaveVec) :
    embedWave hd k = 0 ↔ k = 0 := by
  constructor
  · intro h
    apply embedWave_inj hd
    rw [h, embedWave_zero]
  · intro h
    subst h
    exact embedWave_zero hd

private lemma embedWave_neg {d : ℕ} (hd : 3 ≤ d) (k : Triads.WaveVec) :
    embedWave hd (-k) = -embedWave hd k := by
  ext i
  by_cases hi : (i : ℕ) < 3 <;> simp [embedWave, hi]

private lemma embedWave_add {d : ℕ} (hd : 3 ≤ d) (k₁ k₂ : Triads.WaveVec) :
    embedWave hd (k₁ + k₂) = embedWave hd k₁ + embedWave hd k₂ := by
  ext i
  by_cases hi : (i : ℕ) < 3 <;> simp [embedWave, hi, Pi.add_apply]

private lemma project_embed {d : ℕ} (hd : 3 ≤ d) (k : Triads.WaveVec) :
    projectWave hd (embedWave hd k) = k := by
  ext j
  simp [projectWave, embedWave, finInclude, j.isLt]

private lemma projectWave_neg {d : ℕ} (hd : 3 ≤ d) (k : WaveVecD d) :
    projectWave hd (-k) = -projectWave hd k := by
  ext j; simp [projectWave]

private lemma waveNormSq_embed {d : ℕ} (hd : 3 ≤ d) (k : Triads.WaveVec) :
    waveNormSq (embedWave hd k) = Triads.waveNormSq k := by
  unfold waveNormSq Triads.waveNormSq embedWave
  have hterm : ∀ i : Fin d,
      (if h : (i : ℕ) < 3 then k ⟨i.1, h⟩ else 0) *
          (if h : (i : ℕ) < 3 then k ⟨i.1, h⟩ else 0) =
        if h : (i : ℕ) < 3 then k ⟨i.1, h⟩ * k ⟨i.1, h⟩ else 0 := by
    intro i
    by_cases hi : (i : ℕ) < 3 <;> simp [hi]
  simp_rw [hterm]
  exact sum_first3 hd fun j => k j * k j

private lemma kDot_embed {d : ℕ} (hd : 3 ≤ d) (k : Triads.WaveVec) (v : Triads.Vec3C) :
    kDot (embedWave hd k) (embedVec hd v) = Triads.kDot k v := by
  unfold kDot Triads.kDot embedWave embedVec
  have hterm : ∀ i : Fin d,
      ((if h : (i : ℕ) < 3 then k ⟨i.1, h⟩ else 0 : ℤ) : ℂ) *
          (if h : (i : ℕ) < 3 then v ⟨i.1, h⟩ else 0) =
        if h : (i : ℕ) < 3 then (k ⟨i.1, h⟩ : ℂ) * v ⟨i.1, h⟩ else 0 := by
    intro i
    by_cases hi : (i : ℕ) < 3 <;> simp [hi]
  simp_rw [hterm]
  exact sum_first3 hd fun j => (k j : ℂ) * v j

private lemma cDot_embed {d : ℕ} (hd : 3 ≤ d) (u v : Triads.Vec3C) :
    cDot (embedVec hd u) (embedVec hd v) = Triads.cDot u v := by
  unfold cDot Triads.cDot embedVec
  have hterm : ∀ i : Fin d,
      (if h : (i : ℕ) < 3 then u ⟨i.1, h⟩ else 0) * (if h : (i : ℕ) < 3 then v ⟨i.1, h⟩ else 0) =
        if h : (i : ℕ) < 3 then u ⟨i.1, h⟩ * v ⟨i.1, h⟩ else 0 := by
    intro i
    by_cases hi : (i : ℕ) < 3 <;> simp [hi]
  simp_rw [hterm]
  exact sum_first3 hd fun j => u j * v j

private lemma embedVec_smul {d : ℕ} (hd : 3 ≤ d) (c : ℂ) (v : Triads.Vec3C) :
    c • embedVec hd v = embedVec hd (c • v) := by
  ext i
  by_cases hi : (i : ℕ) < 3 <;> simp [embedVec, hi, Pi.smul_apply, smul_eq_mul]

private lemma vecConj_embed {d : ℕ} (hd : 3 ≤ d) (v : Triads.Vec3C) :
    vecConj (embedVec hd v) = embedVec hd (Triads.vecConj v) := by
  ext i
  by_cases hi : (i : ℕ) < 3 <;> simp [vecConj, embedVec, Triads.vecConj, hi]

/-- The embedded six-mode triad, as a truncation of a `d`-dimensional record domain. -/
def witnessTruncD (d : ℕ) (hd : 3 ≤ d) : TruncD d where
  K := Triads.witnessK.image (embedWave hd)
  neg_mem := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
    rw [← embedWave_neg]
    refine Finset.mem_image.mpr ⟨-w, ?_, rfl⟩
    simpa [Triads.witnessTrunc] using Triads.witnessTrunc.neg_mem hw

def modeEquiv (d : ℕ) (hd : 3 ≤ d) : (witnessTruncD d hd).K ≃ Triads.witnessTrunc.K where
  toFun k := ⟨projectWave hd k.1, by
    rcases Finset.mem_image.mp k.2 with ⟨w, hw, hwv⟩
    have hproj : projectWave hd k.1 = w := by
      rw [← hwv]
      exact project_embed hd w
    rw [hproj]
    simpa [Triads.witnessTrunc] using hw⟩
  invFun w := ⟨embedWave hd w.1, Finset.mem_image.mpr ⟨w.1, by
    simpa [Triads.witnessTrunc] using w.2, rfl⟩⟩
  left_inv k := by
    apply Subtype.ext
    change embedWave hd (projectWave hd k.1) = k.1
    rcases Finset.mem_image.mp k.2 with ⟨w, _, hwv⟩
    rw [← hwv, project_embed]
  right_inv w := by
    apply Subtype.ext
    simp [project_embed]

@[simp] lemma modeEquiv_val (d : ℕ) (hd : 3 ≤ d) (k : (witnessTruncD d hd).K) :
    (modeEquiv d hd k).1 = projectWave hd k.1 := rfl

@[simp] lemma modeEquiv_symm_val (d : ℕ) (hd : 3 ≤ d) (w : Triads.witnessTrunc.K) :
    ((modeEquiv d hd).symm w).1 = embedWave hd w.1 := rfl

private lemma val_eq_embed (d : ℕ) (hd : 3 ≤ d) (k : (witnessTruncD d hd).K) :
    k.1 = embedWave hd (modeEquiv d hd k).1 := by
  have h := (modeEquiv d hd).left_inv k
  have hs : ((modeEquiv d hd).invFun ((modeEquiv d hd).toFun k)).1 =
      embedWave hd (modeEquiv d hd k).1 := rfl
  rw [← hs, h]

/-- The six-mode witness, written on a `d`-dimensional record domain by padding with zeroes. -/
def stretchWitnessD (d : ℕ) (hd : 3 ≤ d) : ModeField (witnessTruncD d hd) :=
  fun k => embedVec hd (RecordAnomaly.stretchWitnessVal (projectWave hd k.1))

private lemma stretchWitnessD_embed (d : ℕ) (hd : 3 ≤ d) (k : (witnessTruncD d hd).K) :
    stretchWitnessD d hd k =
      embedVec hd (RecordAnomaly.stretchWitness Triads.witnessTrunc (modeEquiv d hd k)) := by
  unfold stretchWitnessD RecordAnomaly.stretchWitness
  rw [modeEquiv_val]

private lemma stretchWitnessD_isIncomp (d : ℕ) (hd : 3 ≤ d) :
    IsIncomp (witnessTruncD d hd) (stretchWitnessD d hd) := by
  intro k
  rw [val_eq_embed d hd k, stretchWitnessD_embed d hd k, kDot_embed]
  exact RecordAnomaly.stretchWitness_isIncomp Triads.witnessTrunc (modeEquiv d hd k)

private lemma project_mem (d : ℕ) (hd : 3 ≤ d) (k : (witnessTruncD d hd).K) :
    projectWave hd k.1 ∈ Triads.witnessK := by
  rcases Finset.mem_image.mp k.2 with ⟨w, hw, hwv⟩
  rw [← hwv, project_embed]
  exact hw

private lemma stretchWitnessD_isReal (d : ℕ) (hd : 3 ≤ d) :
    IsReal (witnessTruncD d hd) (stretchWitnessD d hd) := by
  intro k
  unfold stretchWitnessD
  rw [TruncD.neg_val, projectWave_neg]
  have hmem := project_mem d hd k
  have h3 := RecordAnomaly.stretchWitness_isReal Triads.witnessTrunc
    ⟨projectWave hd k.1, by simpa [Triads.witnessTrunc] using hmem⟩
  have hval : RecordAnomaly.stretchWitnessVal (-projectWave hd k.1) =
      Triads.vecConj (RecordAnomaly.stretchWitnessVal (projectWave hd k.1)) := by
    simpa [RecordAnomaly.stretchWitness] using h3
  rw [hval, vecConj_embed]

private lemma negLap_embed (d : ℕ) (hd : 3 ≤ d) (k : (witnessTruncD d hd).K) :
    negLaplacianMode (witnessTruncD d hd) (stretchWitnessD d hd) k =
      embedVec hd (RecordAnomaly.negLaplacianMode Triads.witnessTrunc
        (RecordAnomaly.stretchWitness Triads.witnessTrunc) (modeEquiv d hd k)) := by
  rw [negLaplacianMode, RecordAnomaly.negLaplacianMode, val_eq_embed d hd k,
    stretchWitnessD_embed d hd k, waveNormSq_embed, embedVec_smul]

private lemma triForm_stretchWitnessD_eq (d : ℕ) (hd : 3 ≤ d) :
    triForm (witnessTruncD d hd) (stretchWitnessD d hd) (stretchWitnessD d hd)
        (negLaplacianMode (witnessTruncD d hd) (stretchWitnessD d hd)) =
      Triads.triForm Triads.witnessTrunc
        (RecordAnomaly.stretchWitness Triads.witnessTrunc)
        (RecordAnomaly.stretchWitness Triads.witnessTrunc)
        (RecordAnomaly.negLaplacianMode Triads.witnessTrunc
          (RecordAnomaly.stretchWitness Triads.witnessTrunc)) := by
  let Td := witnessTruncD d hd
  let uD := stretchWitnessD d hd
  let T3 := Triads.witnessTrunc
  let u3 := RecordAnomaly.stretchWitness T3
  have huI : IsIncomp Td uD := stretchWitnessD_isIncomp d hd
  have huR : IsReal Td uD := stretchWitnessD_isReal d hd
  have h3I := RecordAnomaly.negLaplacianMode_isIncomp T3
    (RecordAnomaly.stretchWitness_isIncomp T3)
  have h3R := RecordAnomaly.negLaplacianMode_isReal T3
    (RecordAnomaly.stretchWitness_isReal T3)
  rw [triForm_eq_triad_sum_of_solenoidal_real Td uD uD
      (negLaplacianMode_isIncomp Td huI) (negLaplacianMode_isReal Td huR),
    Triads.triForm_eq_triad_sum_of_solenoidal_real T3 u3 u3 h3I h3R]
  let e := modeEquiv d hd
  let E : (Td.K × Td.K × Td.K) ≃ (T3.K × T3.K × T3.K) := e.prodCongr (e.prodCongr e)
  unfold closedTriads Triads.closedTriads
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hE : E t = (e t.1, e t.2.1, e t.2.2) := rfl
  rw [hE]
  have hsum : t.1.1 + t.2.1.1 + t.2.2.1 =
      embedWave hd ((e t.1).1 + (e t.2.1).1 + (e t.2.2).1) := by
    rw [val_eq_embed d hd t.1, val_eq_embed d hd t.2.1, val_eq_embed d hd t.2.2,
      embedWave_add, embedWave_add]
  have hcond : t.1.1 + t.2.1.1 + t.2.2.1 = 0 ↔
      (e t.1).1 + (e t.2.1).1 + (e t.2.2).1 = 0 := by
    rw [hsum, embedWave_eq_zero_iff]
  by_cases h0 : t.1.1 + t.2.1.1 + t.2.2.1 = 0
  · have h0' : (e t.1).1 + (e t.2.1).1 + (e t.2.2).1 = 0 := hcond.mp h0
    simp only [h0, h0', ↓reduceIte]
    have hkdot : kDot t.2.1.1 (uD t.1) = Triads.kDot (e t.2.1).1 (u3 (e t.1)) := by
      dsimp only [uD, u3, e]
      rw [val_eq_embed d hd t.2.1, stretchWitnessD_embed d hd t.1, kDot_embed]
    have hc : cDot (uD t.2.1) (negLaplacianMode Td uD t.2.2) =
        Triads.cDot (u3 (e t.2.1))
          (RecordAnomaly.negLaplacianMode T3 u3 (e t.2.2)) := by
      dsimp only [uD, u3, e, Td]
      rw [stretchWitnessD_embed d hd t.2.1, negLap_embed d hd t.2.2, cDot_embed]
    rw [hkdot, hc]
  · have h0' : (e t.1).1 + (e t.2.1).1 + (e t.2.2).1 ≠ 0 := by
      intro h
      exact h0 (hcond.mpr h)
    simp [h0, h0']

/-- A field written on a `d`-dimensional record domain, `d ≥ 3`, by embedding the six-mode
witness into the first three coordinates and setting every later coordinate to zero.
The field is divergence-free and real, every retained wavevector is that embedded closed
triad, and the inviscid enstrophy production equals `2`, unchanged from the three-coordinate
witness. -/
private lemma stretchWitnessD_production (d : ℕ) (hd : 3 ≤ d) :
    enstrophyProduction (witnessTruncD d hd) (stretchWitnessD d hd) = 2 := by
  have hsub : Triads.witnessK ⊆ Triads.witnessTrunc.K := by
    intro x hx
    simpa [Triads.witnessTrunc] using hx
  have h3 := RecordAnomaly.stretchWitness_triForm_negLaplacian Triads.witnessTrunc hsub
  unfold enstrophyProduction
  rw [triForm_stretchWitnessD_eq d hd, h3]
  norm_num

theorem stretching_positive_of_three_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ (T : TruncD d) (u : ModeField T),
      IsIncomp T u ∧ IsReal T u ∧
      (∀ k : T.K, ∃ w ∈ Triads.witnessK, k.1 = embedWave hd w) ∧
      enstrophyProduction T u = 2 ∧ vortexStretching T u = 2 ∧
      0 < enstrophyProduction T u := by
  refine ⟨witnessTruncD d hd, stretchWitnessD d hd, stretchWitnessD_isIncomp d hd,
    stretchWitnessD_isReal d hd, ?_, stretchWitnessD_production d hd, ?_, ?_⟩
  · intro k
    rcases Finset.mem_image.mp k.2 with ⟨w, hw, hwv⟩
    exact ⟨w, hw, hwv.symm⟩
  · simpa [vortexStretching] using stretchWitnessD_production d hd
  · rw [stretchWitnessD_production d hd]
    norm_num

/-! ## A field supported on one 2-plane has no vortex stretching -/

/-- A real vector lies in the span of two directions on the record domain. -/
def VecInSpan {d : ℕ} (b1 b2 v : Fin d → ℝ) : Prop :=
  ∃ x y : ℝ, v = fun i => x * b1 i + y * b2 i

/-- Wavevectors and both parts of every velocity lie in one common 2-plane. -/
def IsPlanar {d : ℕ} (T : TruncD d) (u : ModeField T) : Prop :=
  ∃ b1 b2 : Fin d → ℝ,
    (∀ k : T.K, VecInSpan b1 b2 (fun i => (k.1 i : ℝ))) ∧
    (∀ k : T.K, VecInSpan b1 b2 (reVec (u k))) ∧
    (∀ k : T.K, VecInSpan b1 b2 (imVec (u k)))

def normalize {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if realDot v v = 0 then 0 else v i / Real.sqrt (realDot v v)

/-- Orthonormal frame of the span of two directions, each vector zero or a unit vector. -/
def frame2 {d : ℕ} (b1 b2 : Fin d → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  let e1 := normalize b1
  let v2 := fun i => b2 i - realDot b2 e1 * e1 i
  (e1, normalize v2)

def ofR {d : ℕ} (v : Fin d → ℝ) : VecD d := fun i => (v i : ℂ)

private lemma realDot_comm {d : ℕ} (x y : Fin d → ℝ) : realDot x y = realDot y x := by
  unfold realDot
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma realDot_add_left {d : ℕ} (x y z : Fin d → ℝ) :
    realDot (x + y) z = realDot x z + realDot y z := by
  unfold realDot
  simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma realDot_add_right {d : ℕ} (x y z : Fin d → ℝ) :
    realDot x (y + z) = realDot x y + realDot x z := by
  rw [realDot_comm, realDot_add_left, realDot_comm x y, realDot_comm x z]

private lemma realDot_sub_right {d : ℕ} (x y z : Fin d → ℝ) :
    realDot x (fun i => y i - z i) = realDot x y - realDot x z := by
  unfold realDot
  simp [mul_sub, Finset.sum_sub_distrib]

private lemma realDot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    realDot (fun i => c * x i) y = c * realDot x y := by
  unfold realDot
  simp [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma realDot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    realDot x (fun i => c * y i) = c * realDot x y := by
  rw [realDot_comm, realDot_smul_left, realDot_comm]

private lemma realDot_zero_left {d : ℕ} (y : Fin d → ℝ) : realDot 0 y = 0 := by
  simp [realDot]

private lemma realDot_zero_right {d : ℕ} (x : Fin d → ℝ) : realDot x 0 = 0 := by
  simp [realDot]

private lemma realDot_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ realDot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma realDot_self_eq_zero {d : ℕ} {x : Fin d → ℝ} (h : realDot x x = 0) : x = 0 := by
  ext i
  have h0 : x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp h0

private lemma normalize_of_zero {d : ℕ} {v : Fin d → ℝ} (h : realDot v v = 0) :
    normalize v = 0 := by
  ext i
  simp [normalize, h]

private lemma normalize_self_dot {d : ℕ} (v : Fin d → ℝ) :
    realDot (normalize v) (normalize v) = if realDot v v = 0 then 0 else 1 := by
  by_cases h : realDot v v = 0
  · rw [normalize_of_zero h, realDot_zero_left, h]
    exact (ite_eq_left (rfl : (0 : ℝ) = 0)).symm
  · unfold normalize realDot
    have hsum : ¬ (∑ i : Fin d, v i * v i = 0) := by
      simpa [realDot] using h
    have hfun :
        (fun i => if ∑ j : Fin d, v j * v j = 0 then (0 : ℝ)
          else v i / Real.sqrt (∑ j : Fin d, v j * v j)) =
        fun i => v i / Real.sqrt (∑ j : Fin d, v j * v j) := by
      ext i
      exact ite_eq_right hsum
    rw [hfun, ite_eq_right hsum]
    simp_rw [div_mul_div_comm]
    rw [← Finset.sum_div]
    have hs2 : Real.sqrt (∑ i : Fin d, v i * v i) * Real.sqrt (∑ i : Fin d, v i * v i) =
        ∑ i : Fin d, v i * v i := by
      rw [← sq, Real.sq_sqrt (by simpa [realDot] using realDot_self_nonneg v)]
    rw [hs2]
    exact div_self hsum

private lemma normalize_mul {d : ℕ} (v : Fin d → ℝ) (hv : realDot v v ≠ 0) :
    v = fun i => Real.sqrt (realDot v v) * normalize v i := by
  ext i
  have hs0 : Real.sqrt (realDot v v) ≠ 0 := by
    intro hz
    apply hv
    rw [← Real.sq_sqrt (realDot_self_nonneg v), hz, sq, mul_zero]
  rw [normalize, ite_eq_right hv]
  exact (mul_div_cancel₀ (v i) hs0).symm

private lemma frame_v2 {d : ℕ} (b1 b2 : Fin d → ℝ) :
    (fun i => b2 i - realDot b2 (normalize b1) * (normalize b1) i) =
      fun i => b2 i - realDot b2 (frame2 b1 b2).1 * (frame2 b1 b2).1 i := rfl

private lemma frame_ortho {d : ℕ} (b1 b2 : Fin d → ℝ) :
    realDot (frame2 b1 b2).1 (frame2 b1 b2).2 = 0 := by
  show realDot (normalize b1)
      (normalize (fun i => b2 i - realDot b2 (normalize b1) * (normalize b1) i)) = 0
  set e1 := normalize b1
  set v2 := fun i => b2 i - realDot b2 e1 * e1 i
  have hself := normalize_self_dot b1
  have horth : realDot e1 v2 = 0 := by
    unfold realDot
    have hterm : ∀ i, e1 i * v2 i = e1 i * b2 i - realDot b2 e1 * (e1 i * e1 i) := by
      intro i
      simp [v2]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change realDot e1 b2 - realDot b2 e1 * realDot e1 e1 = 0
    rw [realDot_comm e1 b2]
    by_cases h0 : realDot b1 b1 = 0
    · have he0 : e1 = 0 := normalize_of_zero h0
      simp [he0, realDot]
    · simp only [h0, ite_false] at hself
      rw [hself, mul_one, sub_self]
  by_cases hv : realDot v2 v2 = 0
  · rw [normalize_of_zero hv, realDot_zero_right]
  · rw [show normalize v2 = fun i => (Real.sqrt (realDot v2 v2))⁻¹ * v2 i by
      ext i
      rw [normalize, ite_eq_right hv, div_eq_mul_inv]
      ring]
    rw [realDot_smul_right, horth, mul_zero]

private lemma frame_norm1 {d : ℕ} (b1 b2 : Fin d → ℝ) :
    realDot (frame2 b1 b2).1 (frame2 b1 b2).1 = 0 ∨
      realDot (frame2 b1 b2).1 (frame2 b1 b2).1 = 1 := by
  unfold frame2
  rw [normalize_self_dot]
  by_cases h : realDot b1 b1 = 0 <;> simp [h]

private lemma frame_norm2 {d : ℕ} (b1 b2 : Fin d → ℝ) :
    realDot (frame2 b1 b2).2 (frame2 b1 b2).2 = 0 ∨
      realDot (frame2 b1 b2).2 (frame2 b1 b2).2 = 1 := by
  unfold frame2
  rw [normalize_self_dot]
  by_cases h : realDot (fun i => b2 i - realDot b2 (normalize b1) * normalize b1 i)
      (fun i => b2 i - realDot b2 (normalize b1) * normalize b1 i) = 0 <;> simp [h]

private lemma span_trans {d : ℕ} {a b c e v : Fin d → ℝ}
    (ha : VecInSpan c e a) (hb : VecInSpan c e b) (hv : VecInSpan a b v) :
    VecInSpan c e v := by
  rcases ha with ⟨a1, a2, rfl⟩
  rcases hb with ⟨b1, b2, rfl⟩
  rcases hv with ⟨x, y, rfl⟩
  refine ⟨x * a1 + y * b1, x * a2 + y * b2, ?_⟩
  ext i
  ring

private lemma span_normalize_src {d : ℕ} (v : Fin d → ℝ) : VecInSpan v 0 (normalize v) := by
  by_cases h : realDot v v = 0
  · refine ⟨0, 0, ?_⟩
    ext i
    simp [normalize, h]
  · refine ⟨(Real.sqrt (realDot v v))⁻¹, 0, ?_⟩
    ext i
    rw [normalize, ite_eq_right h, div_eq_mul_inv]
    ring

private lemma span_src_normalize {d : ℕ} (v : Fin d → ℝ) : VecInSpan (normalize v) 0 v := by
  by_cases h : realDot v v = 0
  · refine ⟨0, 0, ?_⟩
    ext i
    have hv0 := realDot_self_eq_zero h
    simp [hv0]
  · refine ⟨Real.sqrt (realDot v v), 0, ?_⟩
    ext i
    have hs0 : Real.sqrt (realDot v v) ≠ 0 := by
      intro hz
      apply h
      have hs := Real.sq_sqrt (realDot_self_nonneg v)
      rw [hz, sq, mul_zero] at hs
      exact hs.symm
    rw [normalize, ite_eq_right h]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    exact (mul_div_cancel₀ (v i) hs0).symm

private lemma span_right_zero {d : ℕ} {e v : Fin d → ℝ} (hv : VecInSpan e 0 v) :
    VecInSpan e (fun _ => (0 : ℝ)) v := hv

private lemma span_swap {d : ℕ} {a b v : Fin d → ℝ} (hv : VecInSpan a b v) : VecInSpan b a v := by
  rcases hv with ⟨x, y, rfl⟩
  refine ⟨y, x, ?_⟩
  ext i
  ring

private lemma span_add {d : ℕ} {b1 b2 v w : Fin d → ℝ}
    (hv : VecInSpan b1 b2 v) (hw : VecInSpan b1 b2 w) : VecInSpan b1 b2 (v + w) := by
  rcases hv with ⟨x, y, rfl⟩
  rcases hw with ⟨x', y', rfl⟩
  refine ⟨x + x', y + y', ?_⟩
  ext i
  simp [Pi.add_apply]
  ring

private lemma span_smul {d : ℕ} {b1 b2 v : Fin d → ℝ} (c : ℝ) (hv : VecInSpan b1 b2 v) :
    VecInSpan b1 b2 (fun i => c * v i) := by
  rcases hv with ⟨x, y, rfl⟩
  refine ⟨c * x, c * y, ?_⟩
  ext i
  ring

private lemma span_frame {d : ℕ} (b1 b2 v : Fin d → ℝ) (hv : VecInSpan b1 b2 v) :
    VecInSpan (frame2 b1 b2).1 (frame2 b1 b2).2 v := by
  unfold frame2
  set e1 := normalize b1
  set v2 := fun i => b2 i - realDot b2 e1 * e1 i
  set e2 := normalize v2
  have hb1 : VecInSpan e1 e2 b1 := by
    rcases span_src_normalize b1 with ⟨c, _, hb⟩
    refine ⟨c, 0, ?_⟩
    simpa using hb
  have hv2 : VecInSpan e1 e2 v2 := by
    rcases span_src_normalize v2 with ⟨c, _, hb⟩
    refine ⟨0, c, ?_⟩
    simpa using hb
  have he1s : VecInSpan e1 e2 (fun i => realDot b2 e1 * e1 i) := by
    refine ⟨realDot b2 e1, 0, ?_⟩
    ext i
    simp
  have hb2 : VecInSpan e1 e2 b2 := by
    have hadd := span_add hv2 he1s
    have heq : v2 + (fun i => realDot b2 e1 * e1 i) = b2 := by
      ext i
      simp [v2, Pi.add_apply]
    rw [← heq]
    exact hadd
  exact span_trans hb1 hb2 hv

private lemma recompose_ortho {d : ℕ} {e1 e2 v : Fin d → ℝ}
    (h1 : realDot e1 e1 = 0 ∨ realDot e1 e1 = 1)
    (h2 : realDot e2 e2 = 0 ∨ realDot e2 e2 = 1)
    (ho : realDot e1 e2 = 0) (hv : VecInSpan e1 e2 v) :
    v = fun i => realDot v e1 * e1 i + realDot v e2 * e2 i := by
  rcases hv with ⟨x, y, rfl⟩
  have hx : realDot (fun i => x * e1 i + y * e2 i) e1 = x * realDot e1 e1 := by
    have hsplit : realDot (fun i => x * e1 i + y * e2 i) e1 =
        realDot (fun i => x * e1 i) e1 + realDot (fun i => y * e2 i) e1 := by
      unfold realDot
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hsplit, realDot_smul_left, realDot_smul_left, realDot_comm e2 e1, ho, mul_zero, add_zero]
  have hy : realDot (fun i => x * e1 i + y * e2 i) e2 = y * realDot e2 e2 := by
    have hsplit : realDot (fun i => x * e1 i + y * e2 i) e2 =
        realDot (fun i => x * e1 i) e2 + realDot (fun i => y * e2 i) e2 := by
      unfold realDot
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hsplit, realDot_smul_left, realDot_smul_left, ho, mul_zero, zero_add]
  ext i
  rw [hx, hy]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [realDot_self_eq_zero h1, realDot_self_eq_zero h2]
    simp [realDot]
  · rw [realDot_self_eq_zero h1, h2]
    simp [realDot]
  · rw [realDot_self_eq_zero h2, h1]
    simp [realDot]
  · rw [h1, h2]
    ring

private lemma geom6_zero (a1 a2 b1 b2 c1 c2 : ℝ)
    (hr1 : c1 = -a1 - b1) (hr2 : c2 = -a2 - b2) :
    (a1 * b2 - a2 * b1) * (b1 * c1 + b2 * c2) * (c1 * c1 + c2 * c2) +
        (a1 * c2 - a2 * c1) * (c1 * b1 + c2 * b2) * (b1 * b1 + b2 * b2) +
        (b1 * a2 - b2 * a1) * (a1 * c1 + a2 * c2) * (c1 * c1 + c2 * c2) +
        (b1 * c2 - b2 * c1) * (c1 * a1 + c2 * a2) * (a1 * a1 + a2 * a2) +
        (c1 * a2 - c2 * a1) * (a1 * b1 + a2 * b2) * (b1 * b1 + b2 * b2) +
        (c1 * b2 - c2 * b1) * (b1 * a1 + b2 * a2) * (a1 * a1 + a2 * a2) = 0 := by
  subst hr1
  subst hr2
  ring

end

end Unification.RecordAnomalyD

#print axioms Unification.RecordAnomalyD.stretching_positive_of_three_le

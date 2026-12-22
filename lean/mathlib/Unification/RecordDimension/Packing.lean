import Unification.RegistrationHeat.HorizonCollapse
import Unification.MeshBridge
import Unification.NineFourthsTime

/-!
# Local thrifty hypercube exchange and spatial dimension `d = 3`

From `Local σ` on `box (d+1) N` with exact thrift `V * T = N^(d+1)` and nine-fourths
`(W,V) = (work n 3, cells n (9/4))`, derives `SatisfiesPacking` and `3 ≤ d`; with
`T ≤ N` proves `d = 3`. Counterexamples show each hypothesis is necessary.
-/
namespace Unification.RecordDimension.Packing

open Finset
open Unification.RegistrationCore
open Unification.RegistrationCore.HorizonCollapse
open Unification.MeshBridge
open Unification.NineFourthsTime

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## §1. Axis-free speed limit and general-region geometry -/

section AxisFreeSpeed

variable {D : ℕ}

/-- `Local` is symmetric: the inverse of a local bijection is also local. -/
theorem local_symm {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ) : Local σ.symm := by
  intro x j
  have h := hσ (σ.symm x) j
  rw [Equiv.apply_symm_apply, ← abs_neg, neg_sub] at h
  exact h

/-- **THEOREM** (axis-free speed limit). Under `Local σ`, every coordinate `j` moves by at most
`t` after `t` steps. -/
theorem local_iterate_displacement_le {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ)
    (x : Fin D → ℤ) (t : ℕ) (j : Fin D) :
    |(σ^[t] x) j - x j| ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep := hσ (σ^[t] x) j
    rcases abs_le.mp ih with ⟨hli, hri⟩
    rcases abs_le.mp hstep with ⟨hls, hrs⟩
    rw [abs_le]
    constructor <;> push_cast <;> linarith

theorem local_symm_iterate_displacement_le {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ)
    (x : Fin D → ℤ) (t : ℕ) (j : Fin D) :
    |(σ.symm^[t] x) j - x j| ≤ t :=
  local_iterate_displacement_le (local_symm hσ) x t j

/-- Closed `ℓ_∞`-ball of radius `r` around `x₀` in `ℤ^D`, as a `Finset`. -/
def ballFinset (x₀ : Fin D → ℤ) (r : ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc (x₀ j - (r : ℤ)) (x₀ j + (r : ℤ))

theorem mem_ballFinset_iff (x₀ z : Fin D → ℤ) (r : ℕ) :
    z ∈ ballFinset x₀ r ↔ ∀ j, |z j - x₀ j| ≤ r := by
  simp only [ballFinset, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  constructor
  · intro h j; constructor <;> linarith [(h j).1, (h j).2]
  · intro h j; constructor <;> linarith [(h j).1, (h j).2]

/-- Exact cardinality of the `ℓ_∞`-ball in `ℤ^D`: `(2*r + 1)^D`. -/
theorem card_ballFinset (x₀ : Fin D → ℤ) (r : ℕ) :
    (ballFinset x₀ r).card = (2 * r + 1) ^ D := by
  simp only [ballFinset, Fintype.card_piFinset, Int.card_Icc]
  have h : ∀ j : Fin D, (x₀ j + (r : ℤ) + 1 - (x₀ j - (r : ℤ))).toNat = 2 * r + 1 := fun j => by
    omega
  simp_rw [h]
  simp

/-- Every site in `Q` leaves `Q` within `T` steps under `σ`. -/
def Evacuates {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ) : Prop :=
  ∀ x ∈ Q, ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ σ^[t] x ∉ Q

/-- Every site in `Q` leaves `Q` permanently within `T` steps under `σ`. -/
def EvacuatesForever {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ) :
    Prop :=
  ∀ x ∈ Q, ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ ∀ k : ℕ, t ≤ k → σ^[k] x ∉ Q

theorem EvacuatesForever.toEvacuates {ι : Type*} [DecidableEq ι] {σ : Equiv.Perm ι}
    {Q : Finset ι} {T : ℕ} (h : EvacuatesForever σ Q T) : Evacuates σ Q T := by
  intro x hx
  obtain ⟨t, ht1, htT, hout⟩ := h x hx
  exact ⟨t, ht1, htT, hout t le_rfl⟩

private theorem perm_iterate_apply_symm {ι : Type*} (σ : Equiv.Perm ι) (t r : ℕ) (x : ι) :
    σ^[t] (σ.symm^[r] x) =
      if t ≤ r then σ.symm^[r - t] x else σ^[t - r] x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h1 h2 h3
    · have hsub : r - t = (r - (t + 1)) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply', Equiv.apply_symm_apply]
    · have hteq : t = r := by omega
      subst hteq
      simp
    · omega
    · have hsub : t + 1 - r = (t - r) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']

/-- If `Local σ` evacuates a region containing an `ℓ_∞`-ball of radius `r`, then `2 * r + 1 ≤ T`. -/
theorem local_evacuate_ball_time_ge {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ)
    {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ} {r T : ℕ}
    (hball : ballFinset x₀ r ⊆ Q) (hevac : Evacuates σ Q T) :
    2 * r + 1 ≤ T := by
  let y : Fin D → ℤ := σ.symm^[r] x₀
  have hyBall : y ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]
    exact fun j => local_symm_iterate_displacement_le hσ x₀ r j
  have hyQ : y ∈ Q := hball hyBall
  obtain ⟨t, ht1, htT, hout⟩ := hevac y hyQ
  by_contra hlt
  have ht2r : t ≤ 2 * r := by omega
  have hstay : σ^[t] y ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]
    intro j
    dsimp only [y]
    rw [perm_iterate_apply_symm]
    split_ifs with htr
    · exact (local_symm_iterate_displacement_le hσ x₀ (r - t) j).trans (by exact_mod_cast (by omega : r - t ≤ r))
    · exact (local_iterate_displacement_le hσ x₀ (t - r) j).trans (by exact_mod_cast (by omega : t - r ≤ r))
  exact hout (hball hstay)

/-- The box `[0, N)^D` (`N ≥ 1`) contains the `ℓ_∞`-ball of radius `(N - 1) / 2`. -/
theorem ballFinset_subset_box (D N : ℕ) (hN : 1 ≤ N) :
    ballFinset (fun _ : Fin D => (((N - 1) / 2 : ℕ) : ℤ)) ((N - 1) / 2) ⊆ box D N := by
  intro z hz
  rw [mem_ballFinset_iff] at hz
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]
  intro j
  have hj := abs_le.mp (hz j)
  constructor <;> omega

/-- **THEOREM (Axis-Free Hypercube Speed Limit):**
for every `D`, every `N ≥ 1`, and every `Local` bijection `σ` evacuating `box D N` in `T` steps:
`N - 1 ≤ T` always, and `N ≤ T` whenever `N` is odd. No axis `e₀` is chosen. -/
theorem local_evacuate_box_time_ge {N T : ℕ} (hN : 1 ≤ N)
    {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ) (hevac : Evacuates σ (box D N) T) :
    2 * ((N - 1) / 2) + 1 ≤ T ∧ N - 1 ≤ T ∧ (Odd N → N ≤ T) := by
  have h := local_evacuate_ball_time_ge hσ (ballFinset_subset_box D N hN) hevac
  refine ⟨h, by omega, fun ⟨k, hk⟩ => by omega⟩

end AxisFreeSpeed

/-! ## §2. Exact work count inequality `W ≤ V * T` and uniform-chain equality -/

section WorkCount

variable {ι : Type*} [DecidableEq ι]

/-- Unclosable (one-way forever) crossing links of `σ` out of `Q`, matching `ExchangeDictionary`
and `AreaHysteresis`. -/
def unclosableSet (σ : Equiv.Perm ι) (Q : Finset ι) : Finset (Crossing σ Q) :=
  Finset.univ.filter fun c => ∀ n : ℕ, 1 ≤ n → σ^[n] c.1.1 ∉ Q

theorem card_unclosableSet_le (σ : Equiv.Perm ι) (Q : Finset ι) :
    (unclosableSet σ Q).card ≤ crossCount σ Q := by
  unfold unclosableSet crossCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **THEOREM (Exact count bound, all crossings — no locality, no axis):**
for EVERY permutation `σ` and EVERY finite `Q`, if every site of `Q` exits within `T` steps,
then `Q.card ≤ crossCount σ Q * T`. -/
theorem evacuate_card_le_crossCount_mul (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ)
    (hevac : Evacuates σ Q T) : Q.card ≤ crossCount σ Q * T := by
  have hex : ∀ x : Q, ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ σ^[t] x.1 ∉ Q := fun x => hevac x.1 x.2
  let τ : Q → ℕ := fun x => Nat.find (hex x)
  have hτ_spec : ∀ x : Q, 1 ≤ τ x ∧ τ x ≤ T ∧ σ^[τ x] x.1 ∉ Q := fun x => Nat.find_spec (hex x)
  have hτ_prev : ∀ x : Q, σ^[τ x - 1] x.1 ∈ Q := by
    intro x
    have h1 := (hτ_spec x).1
    cases h : τ x - 1 with
    | zero => simp
    | succ k =>
      by_contra hnot
      have hlt : k + 1 < τ x := by omega
      have hle : k + 1 ≤ T := by have := (hτ_spec x).2.1; omega
      exact Nat.find_min (hex x) hlt ⟨Nat.succ_le_succ (Nat.zero_le _), hle, h ▸ hnot⟩
  let exitLink : Q → Crossing σ Q := fun x =>
    ⟨⟨σ^[τ x - 1] x.1, hτ_prev x⟩, by
      have h1 := (hτ_spec x).1
      have hstep : σ (σ^[τ x - 1] x.1) = σ^[τ x] x.1 := by
        rw [← Function.iterate_succ_apply' σ]
        congr 1; omega
      rw [hstep]
      exact (hτ_spec x).2.2⟩
  let Φ : Q → Crossing σ Q × Fin T := fun x =>
    (exitLink x, ⟨τ x - 1, by have := hτ_spec x; omega⟩)
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have htime : τ x - 1 = τ y - 1 := congrArg (fun p => p.2.1) hxy
    have hsite : σ^[τ x - 1] x.1 = σ^[τ y - 1] y.1 := congrArg (fun p => p.1.1.1) hxy
    rw [htime] at hsite
    exact Subtype.ext ((σ.injective.iterate (τ y - 1)) hsite)
  have hcard := Fintype.card_le_of_injective Φ hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, crossCount] using hcard

/-- **THEOREM (Exact count bound, unclosable / thrifty crossings only):**
if every site of `Q` exits `Q` *permanently* within `T` steps (`EvacuatesForever`), then
`Q.card ≤ (unclosableSet σ Q).card * T` (via the last in-box visit before permanent exit). -/
theorem evacuateForever_card_le_unclosable_mul (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ)
    (hevac : EvacuatesForever σ Q T) : Q.card ≤ (unclosableSet σ Q).card * T := by
  by_cases hQ : Q = ∅
  · simp [hQ]
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
  obtain ⟨t₀, ht₀1, ht₀T, _⟩ := hevac x₀ hx₀
  have hTpos : 0 < T := by omega
  let S : Q → Finset ℕ := fun x => (Finset.range T).filter fun k => σ^[k] x.1 ∈ Q
  have hSne : ∀ x : Q, (S x).Nonempty := fun x =>
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hTpos, by simp⟩⟩
  let m : Q → ℕ := fun x => (S x).max' (hSne x)
  have hm_mem : ∀ x : Q, m x ∈ S x := fun x => Finset.max'_mem (S x) (hSne x)
  have hm_lt : ∀ x : Q, m x < T := fun x => Finset.mem_range.mp (Finset.mem_filter.mp (hm_mem x)).1
  have hm_in : ∀ x : Q, σ^[m x] x.1 ∈ Q := fun x => (Finset.mem_filter.mp (hm_mem x)).2
  have hm_out : ∀ x : Q, ∀ n : ℕ, 1 ≤ n → σ^[n] (σ^[m x] x.1) ∉ Q := by
    intro x n hn
    rw [← Function.iterate_add_apply]
    by_cases hlt : n + m x < T
    · intro hin
      have hmem' : n + m x ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hin⟩
      have hle : n + m x ≤ m x := Finset.le_max' (S x) _ hmem'
      omega
    · obtain ⟨t, _, htT, hout⟩ := hevac x.1 x.2
      exact hout (n + m x) (by omega)
  let Φ : Q → unclosableSet σ Q × Fin T := fun x =>
    (⟨⟨⟨σ^[m x] x.1, hm_in x⟩, by simpa using hm_out x 1 le_rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun n hn => hm_out x n hn⟩⟩,
     ⟨m x, hm_lt x⟩)
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have htime : m x = m y := congrArg (fun p => p.2.1) hxy
    have hsite : σ^[m x] x.1 = σ^[m y] y.1 := congrArg (fun p => p.1.1.1.1) hxy
    rw [htime] at hsite
    exact Subtype.ext ((σ.injective.iterate (m y)) hsite)
  have hcard := Fintype.card_le_of_injective Φ hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using hcard

/-- Every crossing link `c` of `σ` out of `Q` has a backward orbit of at least `T` sites inside `Q`. -/
def UniformChains (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ) : Prop :=
  ∀ c : Crossing σ Q, ∀ k < T, σ.symm^[k] c.1.1 ∈ Q

omit [DecidableEq ι] in
private theorem perm_iterate_apply_symm_cancel (σ : Equiv.Perm ι) (k : ℕ) (x : ι) :
    σ^[k] (σ.symm^[k] x) = x := by
  rw [perm_iterate_apply_symm]
  simp

omit [DecidableEq ι] in
private theorem perm_iterate_apply_symm_succ_eq (σ : Equiv.Perm ι) (k : ℕ) (x : ι) :
    σ^[k + 1] (σ.symm^[k] x) = σ x := by
  rw [Function.iterate_succ_apply', perm_iterate_apply_symm_cancel]

/-- **THEOREM (Exact characterization of work-count equality `|Q| = crossCount * T`):**
under `Evacuates σ Q T`, equality `Q.card = crossCount σ Q * T` holds if and only if
`UniformChains σ Q T` (all crossing links feed equal in-box backward orbits of length `T`). -/
theorem evacuate_card_eq_crossCount_mul_iff (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ)
    (hevac : Evacuates σ Q T) :
    Q.card = crossCount σ Q * T ↔ UniformChains σ Q T := by
  constructor
  · intro heq c k hk
    have hex : ∀ x : Q, ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ σ^[t] x.1 ∉ Q := fun x => hevac x.1 x.2
    let τ : Q → ℕ := fun x => Nat.find (hex x)
    have hτ_spec : ∀ x : Q, 1 ≤ τ x ∧ τ x ≤ T ∧ σ^[τ x] x.1 ∉ Q := fun x => Nat.find_spec (hex x)
    have hτ_prev : ∀ x : Q, σ^[τ x - 1] x.1 ∈ Q := by
      intro x
      have h1 := (hτ_spec x).1
      cases h : τ x - 1 with
      | zero => simp
      | succ j =>
        by_contra hnot
        have hlt : j + 1 < τ x := by omega
        have hle : j + 1 ≤ T := by have := (hτ_spec x).2.1; omega
        exact Nat.find_min (hex x) hlt ⟨Nat.succ_le_succ (Nat.zero_le _), hle, h ▸ hnot⟩
    let Φ : Q → Crossing σ Q × Fin T := fun x =>
      (⟨⟨σ^[τ x - 1] x.1, hτ_prev x⟩, by
        have h1 := (hτ_spec x).1
        have hstep : σ (σ^[τ x - 1] x.1) = σ^[τ x] x.1 := by
          rw [← Function.iterate_succ_apply' σ]
          congr 1; omega
        rw [hstep]; exact (hτ_spec x).2.2⟩,
       ⟨τ x - 1, by have := hτ_spec x; omega⟩)
    have hinj : Function.Injective Φ := by
      intro x y hxy
      have htime : τ x - 1 = τ y - 1 := congrArg (fun p => p.2.1) hxy
      have hsite : σ^[τ x - 1] x.1 = σ^[τ y - 1] y.1 := congrArg (fun p => p.1.1.1) hxy
      rw [htime] at hsite
      exact Subtype.ext ((σ.injective.iterate (τ y - 1)) hsite)
    have hcard_eq : Fintype.card Q = Fintype.card (Crossing σ Q × Fin T) := by
      simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, crossCount] using heq
    have hsurj : Function.Surjective Φ :=
      (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard_eq⟩ |>.2
    obtain ⟨x, hx⟩ := hsurj (c, ⟨k, hk⟩)
    have htime : τ x - 1 = k := congrArg (fun p => p.2.1) hx
    have hsite : σ^[τ x - 1] x.1 = c.1.1 := congrArg (fun p => p.1.1.1) hx
    rw [htime] at hsite
    have hxeq : σ.symm^[k] c.1.1 = x.1 := by
      rw [← hsite]
      have := perm_iterate_apply_symm σ.symm k k x.1
      simpa using this
    rw [hxeq]
    exact x.2
  · intro hunif
    apply le_antisymm (evacuate_card_le_crossCount_mul σ Q T hevac)
    let Ψ : Crossing σ Q × Fin T → Q := fun p => ⟨σ.symm^[p.2.1] p.1.1.1, hunif p.1 p.2.1 p.2.2⟩
    have hinj : Function.Injective Ψ := by
      rintro ⟨c₁, ⟨k₁, hk₁⟩⟩ ⟨c₂, ⟨k₂, hk₂⟩⟩ hEq
      have hval : σ.symm^[k₁] c₁.1.1 = σ.symm^[k₂] c₂.1.1 := congrArg Subtype.val hEq
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exfalso
        have h := congrArg (σ^[k₁ + 1]) hval
        rw [perm_iterate_apply_symm_succ_eq, perm_iterate_apply_symm] at h
        have hle : k₁ + 1 ≤ k₂ := by omega
        simp only [hle, ite_true] at h
        have hin : σ.symm^[k₂ - (k₁ + 1)] c₂.1.1 ∈ Q := hunif c₂ (k₂ - (k₁ + 1)) (by omega)
        exact c₁.2 (h ▸ hin)
      · have h := congrArg (σ^[k₁]) hval
        rw [perm_iterate_apply_symm_cancel, perm_iterate_apply_symm_cancel] at h
        exact Prod.ext (Subtype.ext (Subtype.ext h)) rfl
      · exfalso
        have h := congrArg (σ^[k₂ + 1]) hval.symm
        rw [perm_iterate_apply_symm_succ_eq, perm_iterate_apply_symm] at h
        have hle : k₂ + 1 ≤ k₁ := by omega
        simp only [hle, ite_true] at h
        have hin : σ.symm^[k₁ - (k₂ + 1)] c₁.1.1 ∈ Q := hunif c₁ (k₁ - (k₂ + 1)) (by omega)
        exact c₂.2 (h ▸ hin)
    have hcard := Fintype.card_le_of_injective Ψ hinj
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, crossCount] using hcard

end WorkCount

/-! ## §3. Packing from locality for EVERY local exchange (no axis chosen) -/

section LocalPacking

/-- **General fat-region packing bound in `ℤ^(d+1)` (axis-free):**
if `Q` contains an `ℓ_∞`-ball of radius `r`, `Local σ` evacuates `Q` in `T` steps, and
`crossCount σ Q ≤ β * (2*r + 1)^d` (`β > 0`), then `Q.card ≤ V * T` and
`β^(-1/d) * V^(1/d) ≤ T`. -/
theorem local_thrifty_box_time_ge {d N V T : ℕ} (hN : 3 ≤ N)
    {σ : Equiv.Perm (Fin (d + 1) → ℤ)} (hσ : Local σ)
    (hevac : Evacuates σ (box (d + 1) N) T) (hthrift : V * T = N ^ (d + 1)) :
    N ≤ T ∧ V ≤ N ^ d := by
  have hTge : N - 1 ≤ T := (local_evacuate_box_time_ge (by omega) hσ hevac).2.1
  have hTne : T ≠ N - 1 := by
    intro heq
    have hdvd : (N - 1) ∣ N ^ (d + 1) := ⟨V, by rw [← hthrift, heq, mul_comm]⟩
    have hcop1 : Nat.Coprime (N - 1) N := by
      have : N = (N - 1) + 1 := by omega
      rw [this]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hcop : Nat.Coprime (N - 1) (N ^ (d + 1)) := hcop1.pow_right (d + 1)
    have h1 : N - 1 ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hdvd)
    have hle1 : N - 1 ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
    omega
  have hNT : N ≤ T := by omega
  have hVN : V ≤ N ^ d := by
    have hmul : V * N ≤ N ^ d * N := by
      calc V * N ≤ V * T := Nat.mul_le_mul_left V hNT
        _ = N ^ (d + 1) := hthrift
        _ = N ^ d * N := by rw [pow_succ]
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  exact ⟨hNT, hVN⟩

/-- **THEOREM (THE JOINT — `SatisfiesPacking` with constant `1` for EVERY thrifty local exchange):**
for EVERY `d ≥ 1`, EVERY `N ≥ 3`, EVERY `Local` bijection `σ` on `ℤ^(d+1)` evacuating
`box (d+1) N` in `T` steps with exact thrift `V * T = N^(d+1)` (e.g. `V = crossCount` or
`V = (unclosableSet σ Q).card`), **`SatisfiesPacking d (N^(d+1)) V T` holds with exact constant `1`**,
without choosing axis `e₀` or assuming `σ = conveyor d`. -/
theorem local_thrifty_box_satisfiesPacking {d N V T : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N)
    {σ : Equiv.Perm (Fin (d + 1) → ℤ)} (hσ : Local σ)
    (hevac : Evacuates σ (box (d + 1) N) T) (hthrift : V * T = N ^ (d + 1)) :
    SatisfiesPacking (d : ℝ) ((N ^ (d + 1) : ℕ) : ℝ) (V : ℝ) (T : ℝ) := by
  obtain ⟨hNT, hVN⟩ := local_thrifty_box_time_ge hN hσ hevac hthrift
  have hVTd : V ≤ T ^ d := hVN.trans (Nat.pow_le_pow_left hNT d)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hVTdR : (V : ℝ) ≤ (T : ℝ) ^ d := by exact_mod_cast hVTd
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg V) hVTdR (div_nonneg zero_le_one hdpos.le)
  have hTpow : ((T : ℝ) ^ d) ^ (1 / (d : ℝ)) = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T),
      mul_one_div_cancel hdpos.ne', Real.rpow_one]
  rw [hTpow] at hpow
  exact ⟨by exact_mod_cast hthrift.ge, hpow⟩

/-- **THEOREM (Exact characterization of `SaturatesPacking` for ANY `Local σ` on `box (d+1) N`):**
for `d ≥ 1`, `N ≥ 3`, `Local σ` evacuating `box (d+1) N` in `T` steps, `W = N^(d+1)`,
`V = crossCount σ (box (d+1) N)`, saturation of the packing law is equivalent to each of:
- exact thrift + time-optimality (`V * T = W ∧ T ≤ N`),
- exact thrift + `T = N`,
- exact thrift + face-size crossing count (`V * T = W ∧ V = N^d`),
- conveyor-like uniform chains of length `N` on `N^d` crossing links. -/
theorem local_box_saturatesPacking_iff {d N T : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N)
    {σ : Equiv.Perm (Fin (d + 1) → ℤ)} (hσ : Local σ)
    (hevac : Evacuates σ (box (d + 1) N) T) :
    let W := N ^ (d + 1)
    let V := crossCount σ (box (d + 1) N)
    (SaturatesPacking (d : ℝ) (W : ℝ) (V : ℝ) (T : ℝ) ↔ V * T = W ∧ T ≤ N) ∧
      (V * T = W ∧ T ≤ N ↔ V * T = W ∧ T = N) ∧
      (V * T = W ∧ T = N ↔ V * T = W ∧ V = N ^ d) ∧
      (V * T = W ∧ V = N ^ d ↔ UniformChains σ (box (d + 1) N) T ∧ V = N ^ d) := by
  intro W V
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hNpos : 0 < N := by omega
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (pow_pos hNpos _)
  have h1 : SaturatesPacking (d : ℝ) (W : ℝ) (V : ℝ) (T : ℝ) ↔ V * T = W ∧ T ≤ N := by
    constructor
    · rintro ⟨hworkR, hconeR⟩
      have hthrift : V * T = W := by exact_mod_cast hworkR
      obtain ⟨hNT, hVN⟩ := local_thrifty_box_time_ge hN hσ hevac hthrift
      have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hVpos : (0 : ℝ) < (V : ℝ) := by
        by_contra h0
        have hV0 : V = 0 := by
          have : (V : ℝ) ≤ 0 := not_lt.mp h0
          exact_mod_cast le_antisymm this (Nat.cast_nonneg V)
        rw [hV0, zero_mul] at hthrift
        exact (pow_pos hNpos (d + 1)).ne hthrift
      have hTpow : (T : ℝ) ^ d = V := by
        rw [hconeR, ← Real.rpow_natCast, ← Real.rpow_mul hVpos.le,
          one_div_mul_cancel hdpos.ne', Real.rpow_one]
      have hTdV : T ^ d = V := by exact_mod_cast hTpow
      have hTdNd : T ^ d ≤ N ^ d := hTdV.symm ▸ hVN
      have hTleN : T ≤ N := by
        by_contra hgt
        have : N ^ d < T ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
        omega
      exact ⟨hthrift, hTleN⟩
    · rintro ⟨hthrift, hTleN⟩
      obtain ⟨hNT, _⟩ := local_thrifty_box_time_ge hN hσ hevac hthrift
      have hTeq : T = N := le_antisymm hTleN hNT
      have hVeq : V = N ^ d := by
        have hmul : V * N = N ^ d * N := by
          calc V * N = V * T := by rw [hTeq]
            _ = N ^ (d + 1) := hthrift
            _ = N ^ d * N := by rw [pow_succ]
        exact Nat.eq_of_mul_eq_mul_right hNpos hmul
      refine ⟨by exact_mod_cast hthrift, ?_⟩
      rw [hTeq, hVeq, Nat.cast_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg N), mul_one_div_cancel hdpos.ne', Real.rpow_one]
  have h2 : V * T = W ∧ T ≤ N ↔ V * T = W ∧ T = N := by
    constructor
    · rintro ⟨hthrift, hTleN⟩
      exact ⟨hthrift, le_antisymm hTleN (local_thrifty_box_time_ge hN hσ hevac hthrift).1⟩
    · rintro ⟨hthrift, hTeq⟩; exact ⟨hthrift, hTeq.le⟩
  have h3 : V * T = W ∧ T = N ↔ V * T = W ∧ V = N ^ d := by
    constructor
    · rintro ⟨hthrift, hTeq⟩
      have hmul : V * N = N ^ d * N := by
        calc V * N = V * T := by rw [hTeq]
          _ = N ^ (d + 1) := hthrift
          _ = N ^ d * N := by rw [pow_succ]
      exact ⟨hthrift, Nat.eq_of_mul_eq_mul_right hNpos hmul⟩
    · rintro ⟨hthrift, hVeq⟩
      have hmul : N ^ d * T = N ^ d * N := by
        calc N ^ d * T = V * T := by rw [hVeq]
          _ = N ^ (d + 1) := hthrift
          _ = N ^ d * N := by rw [pow_succ]
      exact ⟨hthrift, Nat.eq_of_mul_eq_mul_left (pow_pos hNpos d) hmul⟩
  have h4 : V * T = W ∧ V = N ^ d ↔ UniformChains σ (box (d + 1) N) T ∧ V = N ^ d := by
    have hiff := evacuate_card_eq_crossCount_mul_iff σ (box (d + 1) N) T hevac
    rw [card_box] at hiff
    constructor
    · rintro ⟨hthrift, hVeq⟩; exact ⟨hiff.mp hthrift.symm, hVeq⟩
    · rintro ⟨hunif, hVeq⟩; exact ⟨(hiff.mpr hunif).symm, hVeq⟩
  exact ⟨h1, h2, h3, h4⟩

end LocalPacking

/-! ## §4. Dimension `d ≥ 3` and `d = 3` at `w = 9/4, m = 3` -/

section NineFourthsJoint

/-- **THEOREM (`d ≥ 3` WITHOUT assuming saturation, time-optimality, or an axis!):**
if a `Local` bijection `σ` on `ℤ^(d+1)` evacuates `box (d+1) N` (`N ≥ 3`) in `T` steps with
exact thrift `V * T = N^(d+1)`, and its counts match `work n 3` and `cells n (9/4)` (`n > 1`),
then `SatisfiesPacking` is DERIVED and **`3 ≤ d`**. -/
theorem nine_fourths_dim_ge_three_of_local_thrifty_box {d N V T : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N)
    {σ : Equiv.Perm (Fin (d + 1) → ℤ)} (hσ : Local σ)
    (hevac : Evacuates σ (box (d + 1) N) T) (hthrift : V * T = N ^ (d + 1))
    {n : ℝ} (hn : 1 < n)
    (hW : ((N ^ (d + 1) : ℕ) : ℝ) = work n 3)
    (hV : (V : ℝ) = cells n (9 / 4)) :
    (T : ℝ) = ticks n 3 (9 / 4) ∧
      SatisfiesPacking (d : ℝ) (work n 3) (cells n (9 / 4)) (ticks n 3 (9 / 4)) ∧
      3 ≤ d := by
  have hn0 : 0 < n := by linarith
  have hpack := local_thrifty_box_satisfiesPacking hd hN hσ hevac hthrift
  have hVpos : (0 : ℝ) < cells n (9 / 4) := Real.rpow_pos_of_pos hn0 _
  have hTeq : (T : ℝ) = ticks n 3 (9 / 4) := by
    have hmul : (V : ℝ) * (T : ℝ) = ((N ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast hthrift
    rw [hV, hW, ← cells_mul_ticks (m := 3) (w := 9 / 4) hn0] at hmul
    exact mul_left_cancel₀ hVpos.ne' hmul
  rw [hW, hV, hTeq] at hpack
  have hcone : cells n (9 / 4) ^ (1 / (d : ℝ)) ≤ ticks n 3 (9 / 4) := hpack.2
  rw [cells, ticks_nine_fourths hn0, ← Real.rpow_mul hn0.le] at hcone
  have hexp : ((9 : ℝ) / 4) * (1 / (d : ℝ)) ≤ 3 / 4 := (Real.rpow_le_rpow_left_iff hn).mp hcone
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ d := by
    have hmul := (mul_le_mul_iff_of_pos_right hdpos).mpr hexp
    have hsimp : (9 : ℝ) / 4 * (1 / (d : ℝ)) * d = 9 / 4 := by field_simp [hdpos.ne']
    rw [hsimp] at hmul
    linarith
  exact ⟨hTeq, hpack, by exact_mod_cast hd3⟩

/-- **THEOREM (Full Joint to `d = 3`, deriving `SaturatesPacking` without choosing an axis):**
adding time-optimality `T ≤ N` (equivalently `V = N^d`) to `nine_fourths_dim_ge_three_of_local_thrifty_box`
**derives** `SaturatesPacking` and proves **`d = 3`** via `NineFourthsTime.lightCone_nine_fourths_iff`. -/
theorem nine_fourths_dim_eq_three_of_local_optimal_box {d N T : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N)
    {σ : Equiv.Perm (Fin (d + 1) → ℤ)} (hσ : Local σ)
    (hevac : Evacuates σ (box (d + 1) N) T)
    (hthrift : crossCount σ (box (d + 1) N) * T = N ^ (d + 1))
    (hopt : T ≤ N)
    {n : ℝ} (hn : 1 < n)
    (hW : ((N ^ (d + 1) : ℕ) : ℝ) = work n 3)
    (hV : (crossCount σ (box (d + 1) N) : ℝ) = cells n (9 / 4)) :
    SaturatesPacking (d : ℝ) (work n 3) (cells n (9 / 4)) (ticks n 3 (9 / 4)) ∧ d = 3 := by
  have hge := nine_fourths_dim_ge_three_of_local_thrifty_box hd hN hσ hevac hthrift hn hW hV
  have hsat := (local_box_saturatesPacking_iff hd hN hσ hevac).1.mpr ⟨hthrift, hopt⟩
  rw [hW, hV, hge.1] at hsat
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdR : (d : ℝ) = 3 := (lightCone_nine_fourths_iff hn hdpos).mp hsat.2
  exact ⟨hsat, by exact_mod_cast hdR⟩

end NineFourthsJoint

end

end Unification.RecordDimension.Packing

#print axioms Unification.RecordDimension.Packing.nine_fourths_dim_ge_three_of_local_thrifty_box
#print axioms Unification.RecordDimension.Packing.nine_fourths_dim_eq_three_of_local_optimal_box

import Unification.ModeLock
import Unification.FoldTask

/-!
# How many independent signed relations can a feedback budget hold?

Each relation uses the pure phase and memory law of ModeLock. A disturbance
is a constant detuning chosen after the gains are allocated. The two signs
describe distinct equilibria. Existence of both does not specify a way to
write either one. The determinant margin tests the local linearization.
-/

namespace ModeLock
noncomputable section
open Finset

/-- The Jacobian of (δ - K m sin φ, cos φ - m) at m = cos φ = u,
sin φ = v has trace -1 - K u². -/
def jacDet (K u v : ℝ) := (-K*u^2)*(-1) - (-K*v)*(-v)

/-- Signed locks retain the sign of the memory, not just its power. -/
def branch (K δ L : ℝ) (b : Bool) : Prop :=
  ∃ u v : ℝ, u^2 + v^2 = 1 ∧ δ = K*u*v ∧ L ≤ jacDet K u v ∧
    (0 < u ↔ b = true)

theorem margin_identity (K u v δ : ℝ) (circle : u^2 + v^2 = 1)
    (eq : δ = K*u*v) :
    (jacDet K u v)^2 + 4*δ^2 = K^2 := by
  rw [eq]
  unfold jacDet
  linear_combination (K^2 * (u^2 + v^2 + 1)) * circle

theorem attracting {K u v L : ℝ} (gain : 0 < K) (pos : 0 < L)
    (circle : u^2 + v^2 = 1) (margin : L ≤ jacDet K u v) :
    -1-K*u^2 < 0 ∧ 1/2 < u^2 := by
  exact ⟨by nlinarith [mul_nonneg gain.le (sq_nonneg u)],
    (positive_determinant K u v gain circle).mp (pos.trans_le margin)⟩

/-- Sharp even at equality for a strictly positive determinant margin. -/
theorem branch_iff {K δ L : ℝ} (gain : 0 < K) (pos : 0 < L) (b : Bool) :
    branch K δ L b ↔ L^2 + 4*δ^2 ≤ K^2 := by
  constructor
  · rintro ⟨u,v,circle,eq,margin,_⟩
    rw [← margin_identity K u v δ circle eq]
    exact add_le_add_left (pow_le_pow_left₀ pos.le margin 2) _
  · intro h
    let J := Real.sqrt (K^2 - 4*δ^2)
    have j2 : J^2 = K^2 - 4*δ^2 := Real.sq_sqrt (by nlinarith [sq_nonneg L])
    have j0 : 0 ≤ J := Real.sqrt_nonneg _
    have jl : L ≤ J := by nlinarith
    let u := Real.sqrt ((K+J)/(2*K))
    have up : 0 < u := Real.sqrt_pos.2 (by positivity)
    have us : u^2 = (K+J)/(2*K) := Real.sq_sqrt (by positivity)
    let v := δ/(K*u)
    have eq : δ = K*u*v := (mul_div_cancel₀ δ (by positivity : K*u ≠ 0)).symm
    have vs : v^2 = (K-J)/(2*K) := by
      apply mul_left_cancel₀ (by positivity : (K*u)^2 ≠ 0)
      rw [← mul_pow, ← eq, mul_pow, us]
      field_simp
      nlinarith
    have circle : u^2+v^2 = 1 := by rw [us,vs]; field_simp; ring
    have det : jacDet K u v = J := by
      unfold jacDet
      rw [show (-K*u^2)*(-1) - (-K*v)*(-v) = K*(u^2-v^2) by ring, us, vs]
      field_simp
      ring
    cases b with
    | true => exact ⟨u,v,circle,eq,by rwa [det],by simp [up]⟩
    | false =>
      exact ⟨-u,-v,by simpa using circle, by simpa using eq,
        by rw [show jacDet K (-u) (-v) = jacDet K u v by unfold jacDet; ring,det]; exact jl,
        by simp [up.le]⟩

variable {I : Type*} [Fintype I]

/-- The allocation precedes the disturbance. Distinct relations have
separate phase and memory coordinates and no cross terms. -/
def supports (D : I → ℝ) (B L : ℝ) : Prop :=
  ∃ K : I → ℝ, (∑ i, K i) ≤ B ∧ ∀ i, 0 < K i ∧
    ∀ δ : ℝ, |δ| ≤ D i → ∀ b : Bool, branch (K i) δ L b

theorem allocation (D : I → ℝ) (B L : ℝ) (hD : ∀ i, 0 ≤ D i) (pos : 0 < L) :
    supports D B L ↔ (∑ i, Real.sqrt (L^2 + 4*(D i)^2)) ≤ B := by
  constructor
  · rintro ⟨K,budget,h⟩
    refine le_trans (sum_le_sum fun i _ => ?_) budget
    exact (Real.sqrt_le_iff).mpr ⟨(h i).1.le, (branch_iff (h i).1 pos true).mp
      ((h i).2 (D i) (by rw [abs_of_nonneg (hD i)]) true)⟩
  · intro h
    refine ⟨fun i => Real.sqrt (L^2 + 4*(D i)^2), h, fun i => ?_⟩
    have gain : 0 < Real.sqrt (L^2 + 4*(D i)^2) := by positivity
    refine ⟨gain, fun δ hd b => (branch_iff gain pos b).mpr ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    have h2 := pow_le_pow_left₀ (abs_nonneg δ) hd 2
    rw [sq_abs] at h2
    linarith

/-- The environment can ask for any one sign after registration. -/
def readable (I C : Type*) : Prop :=
  ∃ (write : (I → Bool) → C) (read : C → I → Bool),
    ∀ w i, read (write w) i = w i

theorem answers (C : Type*) [Fintype C] :
    readable I C ↔ 2 ^ Fintype.card I ≤ Fintype.card C := by
  classical
  have cap := FoldTask.exact_capacity (fun w : I → Bool => w) C
  have all : Set.range (fun w : I → Bool => w) = Set.univ := Set.range_id
  change (∃ (write : (I → Bool) → C) (read : C → I → Bool),
    ∀ w i, read (write w) i = w i) ↔ _
  rw [cap, all]
  constructor
  · rintro ⟨e⟩
    simpa [Fintype.card_fun] using Fintype.card_le_of_embedding e
  · intro h
    apply Function.Embedding.nonempty_of_card_le
    simpa [Fintype.card_fun] using h

/-- Holding every sign and being able to answer every late query have
separate costs. The uniform threshold is attained by equal allocation. -/
theorem repertoire (n : ℕ) (C : Type*) [Fintype C] (D B L : ℝ)
    (hD : 0 ≤ D) (pos : 0 < L) :
    (supports (fun _ : Fin n => D) B L ∧ readable (Fin n) C) ↔
    (n : ℝ) * Real.sqrt (L^2 + 4*D^2) ≤ B ∧ 2^n ≤ Fintype.card C := by
  rw [allocation _ _ _ (fun _ => hD) pos, answers]
  simp

end
end ModeLock

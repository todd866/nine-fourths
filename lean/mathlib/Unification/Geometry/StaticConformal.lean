import Unification.Geometry.StaticEinstein
import Unification.Geometry.SingleRicci

namespace Unification.Geometry.StaticConformal

open Matrix Jacobson FrameGramSchmidt
open ConformallyFlat (eφ ev_eφ D_eφ)
open ConformalFRW (δ δ_self δ_ne η_apply eta eta_of_zero eta_of_ne ev_C)

noncomputable section

variable {n : ℕ}

/-! ## The metric and its connection -/

/-- The static metric `−e^{2U} (dx⁰)² + e^{2V} |dx|²` on `ℝ^{n+1}`: lapse `N = e^U`, spatial metric
`h = e^{2V} δ`. -/
def confStatic (U V : Scalar (n + 1)) : Metric (n + 1) := diagMetric (Fin.cons U fun _ => V)

/-- The first derivatives of a field at `p`, as numbers. -/
def j1 (f : Scalar (n + 1)) (p : Vec (n + 1)) (a : Fin (n + 1)) : ℝ := ev p (D a f)

/-- The second derivatives of a field at `p`, as numbers. -/
def j2 (f : Scalar (n + 1)) (p : Vec (n + 1)) (a b : Fin (n + 1)) : ℝ := ev p (D a (D b f))

/-- The connection coefficients of `confStatic` at a point, as numbers (`u = ∂U`, `v = ∂V`,
`E = e^{2U − 2V}`). -/
def Gs (u v : Fin (n + 1) → ℝ) (E : ℝ) (a b c : Fin (n + 1)) : ℝ :=
  δ a c * (δ a 0 * u b + (1 - δ a 0) * v b) + δ a b * (δ a 0 * u c + (1 - δ a 0) * v c) +
    δ b c * (δ b 0 * E * u a - (1 - δ b 0) * v a)

/-- Their derivatives `∂_i Γ^a_{bc}`, as numbers. -/
def dGs (u v : Fin (n + 1) → ℝ) (Hu Hv : Fin (n + 1) → Fin (n + 1) → ℝ) (E : ℝ)
    (i a b c : Fin (n + 1)) : ℝ :=
  δ a c * (δ a 0 * Hu i b + (1 - δ a 0) * Hv i b) + δ a b * (δ a 0 * Hu i c + (1 - δ a 0) * Hv i c) +
    δ b c * (δ b 0 * E * (2 * (u i - v i) * u a + Hu i a) - (1 - δ b 0) * Hv i a)

/-- The closed form of the Ricci tensor (`ricci_eq`). -/
def ricciJ (u v : Fin (n + 1) → ℝ) (Hu Hv : Fin (n + 1) → Fin (n + 1) → ℝ) (E : ℝ)
    (b t : Fin (n + 1)) : ℝ :=
  δ b 0 * δ t 0 * E * (∑ a, Hu a a + ∑ a, u a * u a + ((n : ℝ) - 2) * ∑ a, u a * v a) +
    (1 - δ b 0) * (1 - δ t 0) * (-Hu b t - u b * u t + u b * v t + u t * v b -
      ((n : ℝ) - 2) * (Hv b t - v b * v t) -
      δ b t * (∑ a, Hv a a + ((n : ℝ) - 2) * ∑ a, v a * v a + ∑ a, u a * v a))

/-- **THEOREM** (the finite-sum algebra of `ricci_eq`). -/
theorem ricci_sum (u v : Fin (n + 1) → ℝ) (Hu Hv : Fin (n + 1) → Fin (n + 1) → ℝ) (E : ℝ)
    (hu : u 0 = 0) (hv : v 0 = 0) (hHu : ∀ i, Hu 0 i = 0) (hHv : ∀ i, Hv 0 i = 0)
    (hHu' : ∀ i, Hu i 0 = 0) (hHv' : ∀ i, Hv i 0 = 0)
    (hsu : ∀ i j, Hu i j = Hu j i) (hsv : ∀ i j, Hv i j = Hv j i) (b t : Fin (n + 1)) :
    ∑ a, (dGs u v Hu Hv E a a t b - dGs u v Hu Hv E t a a b +
      ∑ e, (Gs u v E a a e * Gs u v E e t b - Gs u v E a t e * Gs u v E e a b)) =
      ricciJ u v Hu Hv E b t := by
  simp only [Gs, dGs, ricciJ]
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩ <;>
  simp only [Fin.sum_univ_succ, δ, Fin.succ_inj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
    ite_true, ite_false, hu, hv, hHu, hHv, hHu', hHv', ite_mul, mul_ite, one_mul, zero_mul,
    mul_zero, sub_zero, zero_sub, add_zero, zero_add, sub_self, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add, add_mul, mul_sub, sub_mul, ← Finset.mul_sum, neg_zero]
  · push_cast
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [← sub_eq_zero]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  · rw [hsu t.succ b.succ, hsv t.succ b.succ]
    rcases eq_or_ne b t with rfl | hbt
    · simp only [ite_true]
      push_cast
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring_nf
      simp only [Finset.sum_neg_distrib]
      ring
    · simp only [hbt, Ne.symm hbt, ite_false]
      push_cast
      ring

variable {U V : Scalar (n + 1)}

/-- `e^{2U − 2V}` at `p`. -/
def ratio (U V : Scalar (n + 1)) (p : Vec (n + 1)) : ℝ := Real.exp (2 * (ev p U - ev p V))

theorem ev_D_cons (U V : Scalar (n + 1)) (p : Vec (n + 1)) (a b : Fin (n + 1)) :
    ev p (D b ((Fin.cons U fun _ => V : Fin (n + 1) → Scalar (n + 1)) a)) =
      δ a 0 * j1 U p b + (1 - δ a 0) * j1 V p b := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
  · simp [j1]
  · simp [j1, δ_ne (Fin.succ_ne_zero a)]

variable (hU : D 0 U = 0) (hV : D 0 V = 0)
include hU hV

/-- **THEOREM** (the connection of `confStatic`). With `∂₀U = ∂₀V = 0`:
`Γ^a_{bc} = δ_{ac} ∂_b f_a + δ_{ab} ∂_c f_a + δ_{bc} (δ_{b0} e^{2U−2V} ∂_a U − (1 − δ_{b0}) ∂_a V)`,
`f₀ = U`, `f_i = V`. -/
theorem ev_gamma (p : Vec (n + 1)) (a b c : Fin (n + 1)) :
    ev p (gamma (confStatic U V) a b c) = Gs (j1 U p) (j1 V p) (ratio U V p) a b c := by
  have hu0 : j1 U p 0 = 0 := by simp [j1, hU]
  have hv0 : j1 V p 0 = 0 := by simp [j1, hV]
  rw [confStatic, SingleRicci.ev_gamma_diag, ev_D_cons, ev_D_cons, ev_D_cons, Gs, η_apply]
  rcases eq_or_ne b c with rfl | hbc
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
    · simp [hu0]
    · simp [δ_ne (Fin.succ_ne_zero a), eta_of_ne (Fin.succ_ne_zero a), ratio, eta_of_zero]
      left; ring
    · simp [hv0, hu0]
    · simp [δ_ne (Fin.succ_ne_zero a), δ_ne (Fin.succ_ne_zero b), eta_of_ne (Fin.succ_ne_zero a),
        eta_of_ne (Fin.succ_ne_zero b)]
      ring
  · simp [δ_ne hbc]

/-- **THEOREM**. `ev_gamma` as an identity of smooth functions. -/
theorem gamma_eq (a b c : Fin (n + 1)) :
    gamma (confStatic U V) a b c =
      C (δ a c * δ a 0) * D b U + C (δ a c * (1 - δ a 0)) * D b V +
      (C (δ a b * δ a 0) * D c U + C (δ a b * (1 - δ a 0)) * D c V) +
      (C (δ b c * δ b 0) * eφ (U - V) 2 * D a U - C (δ b c * (1 - δ b 0)) * D a V) := by
  apply Subtype.ext; funext p
  change ev p (gamma (confStatic U V) a b c) = ev p (C (δ a c * δ a 0) * D b U +
    C (δ a c * (1 - δ a 0)) * D b V + (C (δ a b * δ a 0) * D c U + C (δ a b * (1 - δ a 0)) * D c V) +
      (C (δ b c * δ b 0) * eφ (U - V) 2 * D a U - C (δ b c * (1 - δ b 0)) * D a V))
  rw [ev_gamma hU hV, Gs]
  simp only [map_add, map_sub, map_mul, ev_C, ev_eφ, ratio, j1]
  ring

/-- **THEOREM** (the derivatives of the connection at a point). -/
theorem ev_D_gamma (p : Vec (n + 1)) (i a b c : Fin (n + 1)) :
    ev p (D i (gamma (confStatic U V) a b c)) =
      dGs (j1 U p) (j1 V p) (j2 U p) (j2 V p) (ratio U V p) i a b c := by
  rw [gamma_eq hU hV]
  simp only [map_add, map_sub, D_mul, D_const, D_eφ, zero_mul, zero_add, map_mul, ev_C, ev_eφ,
    dGs, ratio, j1, j2]
  ring

/-- **THEOREM** (the Ricci tensor of `−e^{2U} (dx⁰)² + e^{2V} |dx|²`, `∂₀U = ∂₀V = 0`, any `n`).
`R₀₀ = e^{2U−2V} (ΔU + |∇U|² + (n − 2) ∇U·∇V)`, `R₀ᵢ = Rᵢ₀ = 0`,
`R_{ij} = −∂_i∂_jU − ∂_iU ∂_jU + ∂_iU ∂_jV + ∂_jU ∂_iV − (n − 2)(∂_i∂_jV − ∂_iV ∂_jV)
  − δ_{ij} (ΔV + (n − 2)|∇V|² + ∇U·∇V)`, flat `Δ`, `∇` (`ricciJ`). Computed from
`Geometry.ricci`. -/
theorem ricci_eq (p : Vec (n + 1)) (b t : Fin (n + 1)) :
    ev p (ricci (confStatic U V) b t) =
      ricciJ (j1 U p) (j1 V p) (j2 U p) (j2 V p) (ratio U V p) b t := by
  have h1 : ∀ f : Scalar (n + 1), D 0 f = 0 → j1 f p 0 = 0 := fun f hf => by simp [j1, hf]
  have h2 : ∀ f : Scalar (n + 1), D 0 f = 0 → ∀ i, j2 f p 0 i = 0 := fun f hf i => by
    simp [j2, D_comm 0 i, hf]
  have h2' : ∀ f : Scalar (n + 1), D 0 f = 0 → ∀ i, j2 f p i 0 = 0 := fun f hf i => by
    simp [j2, hf]
  have hs : ∀ f : Scalar (n + 1), ∀ i k, j2 f p i k = j2 f p k i := fun f i k => by
    simp [j2, D_comm i k]
  rw [← ricci_sum _ _ _ _ _ (h1 U hU) (h1 V hV) (h2 U hU) (h2 V hV) (h2' U hU) (h2' V hV) (hs U)
    (hs V)]
  simp only [ricci, riemann, map_sum, map_add, map_sub, map_mul, ev_gamma hU hV, ev_D_gamma hU hV]

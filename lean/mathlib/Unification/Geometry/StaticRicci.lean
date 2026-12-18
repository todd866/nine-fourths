import Unification.Geometry.FrameGramSchmidt

namespace Unification.Geometry.StaticRicci

open Matrix Jacobson FrameGramSchmidt
open ConformallyFlat (eφ ev_eφ D_eφ)
open ConformalFRW (δ δ_self δ_ne η_apply eta_of_zero eta_of_ne ev_C)
open scoped ContDiff

noncomputable section

variable {n : ℕ}

/-- The static metric `−e^{2U} (dx⁰)² + ∑ (dx^i)²`, as the diagonal metric with `f = (U, 0, …, 0)`. -/
def staticOf (U : Scalar (n + 1)) : Metric (n + 1) := diagMetric (Pi.single 0 U)

theorem staticMetric_eq : staticMetric (n := n) = staticOf halfRadiusSq := rfl

variable (U : Scalar (n + 1))

theorem ev_g (p : Vec (n + 1)) (a b : Fin (n + 1)) :
    ev p ((staticOf U).g a b) = δ a 0 * δ b 0 * (-Real.exp (2 * ev p U)) +
      (1 - δ a 0) * δ a b := by
  rw [staticOf, ev_diag_g, η_apply]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
  · simp only [Pi.single_eq_same, δ_self, eta_of_zero]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [δ_ne (Ne.symm hb), δ_ne hb]
  · simp [Fin.succ_ne_zero, δ_ne (Fin.succ_ne_zero a), eta_of_ne (Fin.succ_ne_zero a)]

theorem ev_diag_inv (f : Fin (n + 1) → Scalar (n + 1)) (x : Vec (n + 1)) (a b : Fin (n + 1)) :
    ev x ((diagMetric f).inv a b) = Real.exp (-2 * ev x (f a)) * minkowskiMatrix (n + 1) a b := rfl

theorem ev_inv (p : Vec (n + 1)) (a b : Fin (n + 1)) :
    ev p ((staticOf U).inv a b) = δ a 0 * δ b 0 * (-Real.exp (-2 * ev p U)) +
      (1 - δ a 0) * δ a b := by
  rw [staticOf, ev_diag_inv, η_apply]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
  · simp only [Pi.single_eq_same, δ_self, eta_of_zero]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [δ_ne (Ne.symm hb), δ_ne hb]
  · simp [Fin.succ_ne_zero, δ_ne (Fin.succ_ne_zero a), eta_of_ne (Fin.succ_ne_zero a)]

theorem g_eq (a b : Fin (n + 1)) :
    (staticOf U).g a b = C (δ a 0 * δ b 0) * (-eφ U 2) + C ((1 - δ a 0) * δ a b) := by
  apply Subtype.ext; funext p
  change ev p ((staticOf U).g a b) = ev p (C (δ a 0 * δ b 0) * (-eφ U 2) + C ((1 - δ a 0) * δ a b))
  rw [ev_g]; simp [ev_eφ]

theorem D_g (i a b : Fin (n + 1)) :
    D i ((staticOf U).g a b) = C (δ a 0 * δ b 0) * -(C 2 * eφ U 2 * D i U) := by
  rw [g_eq, map_add, D_mul, D_const, D_const, map_neg, D_eφ]; ring

theorem ev_D0 (hU0 : D 0 U = 0) (p : Vec (n + 1)) : ev p (D 0 U) = 0 := by rw [hU0, map_zero]

theorem ev_gamma (hU0 : D 0 U = 0) (p : Vec (n + 1)) (a b c : Fin (n + 1)) :
    ev p (gamma (staticOf U) a b c) = δ a 0 * δ b 0 * ev p (D c U) +
      δ a 0 * δ c 0 * ev p (D b U) + δ b 0 * δ c 0 * Real.exp (2 * ev p U) * ev p (D a U) := by
  have h0 := ev_D0 U hU0 p
  simp only [gamma, firstKind, map_sum, map_mul, map_add, map_sub, D_g, ev_C, ev_eφ, map_neg,
    ev_inv]
  rw [Finset.sum_eq_single a]
  · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c, rfl⟩ <;>
    simp [δ_ne (Fin.succ_ne_zero _), h0, neg_mul, Real.exp_neg] <;>
    field_simp
  · intro e _ he
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
    · simp [δ_ne he]
    · simp [δ_ne (Fin.succ_ne_zero _), δ_ne (Ne.symm he)]
  · simp

theorem gamma_eq (hU0 : D 0 U = 0) (a b c : Fin (n + 1)) :
    gamma (staticOf U) a b c = C (δ a 0 * δ b 0) * D c U + C (δ a 0 * δ c 0) * D b U +
      C (δ b 0 * δ c 0) * eφ U 2 * D a U := by
  apply Subtype.ext; funext p
  change ev p (gamma (staticOf U) a b c) = ev p (C (δ a 0 * δ b 0) * D c U +
    C (δ a 0 * δ c 0) * D b U + C (δ b 0 * δ c 0) * eφ U 2 * D a U)
  rw [ev_gamma U hU0]; simp [ev_eφ]

theorem D_gamma (hU0 : D 0 U = 0) (i a b c : Fin (n + 1)) :
    D i (gamma (staticOf U) a b c) = C (δ a 0 * δ b 0) * D i (D c U) +
      C (δ a 0 * δ c 0) * D i (D b U) +
      C (δ b 0 * δ c 0) * (C 2 * eφ U 2 * D i U * D a U + eφ U 2 * D i (D a U)) := by
  rw [gamma_eq U hU0]
  simp only [map_add, D_mul, D_const, D_eφ]; ring

theorem ricci_eq (hU0 : D 0 U = 0) (p : Vec (n + 1)) (b t : Fin (n + 1)) :
    ev p (ricci (staticOf U) b t) = δ b 0 * δ t 0 * Real.exp (2 * ev p U) *
        (∑ i, ev p (D i (D i U)) + ∑ i, ev p (D i U) * ev p (D i U)) -
      ev p (D b (D t U)) - ev p (D b U) * ev p (D t U) := by
  have h0 := ev_D0 U hU0 p
  have hw0 : ∀ i, ev p (D i (D 0 U)) = 0 := fun i => by rw [hU0, map_zero, map_zero]
  have h0w : ∀ i, ev p (D 0 (D i U)) = 0 := fun i => by rw [D_comm, hw0]
  simp only [ricci, riemann, D_gamma U hU0, map_sum, map_add, map_sub, map_mul, ev_C, ev_eφ,
    ev_gamma U hU0]
  simp only [Fin.sum_univ_succ, δ_self, δ_ne (Fin.succ_ne_zero _), h0, hw0, h0w]
  simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub,
    Finset.sum_const_zero, D_comm t b]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_neg_distrib]
  set E := Real.exp (2 * ev p U)
  set S := ∑ x : Fin n, ev p (D x.succ U) * ev p (D x.succ U)
  have sum_c : ∀ c : ℝ, ∀ f : Fin n → ℝ, (∀ x, f x = c * (ev p (D x.succ U) * ev p (D x.succ U))) →
      ∑ x, f x = c * S := fun c f hf => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => hf x
  rw [sum_c (δ t 0 * δ b 0 * E)
      (fun x => ev p (D x.succ U) * (δ t 0 * δ b 0 * E * ev p (D x.succ U))) (fun x => by ring),
    sum_c (δ t 0 * δ b 0 * E)
      (fun x => δ t 0 * ev p (D x.succ U) * (δ b 0 * E * ev p (D x.succ U))) (fun x => by ring),
    sum_c (2 * E) (fun x => 2 * E * ev p (D x.succ U) * ev p (D x.succ U)) (fun x => by ring),
    sum_c (δ t 0 * δ b 0 * E)
      (fun x => δ t 0 * E * ev p (D x.succ U) * (δ b 0 * ev p (D x.succ U))) (fun x => by ring)]
  ring

end

end Unification.Geometry.StaticRicci

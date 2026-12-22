import Unification.Geometry.StaticRicci

/-!
# The Ricci tensor of a diagonal metric with one exponent

For a smooth `V` on `ℝ^{n+1}` and an index `j`, `singleMetric j V` is
`g = η + (e^{2V} − 1) η_{jj} (dx^j)²` (`FrameGramSchmidt.diagMetric` with `f_a = δ_{aj} V`): the flat
metric with the `jj` component rescaled by `e^{2V}`. Everything is computed from `Geometry.gamma`
and `Geometry.ricci`; nothing is supplied.

**THEOREMS.**
* `ev_gamma_diag`: for every diagonal metric `diag(η_aa e^{2f_a})`,
  `Γ^a_{bc} = δ_{ac} ∂_b f_a + δ_{ab} ∂_c f_a − η_{aa} η_{bc} e^{2f_b − 2f_a} ∂_a f_b`.
* `ev_gamma`, `gamma_eq`, `D_gamma`, `ricci_eq`: if `∂_j V = 0`,
  `R_{bt} = −η_{jj} δ_{bj} δ_{tj} e^{2V} ∑_a η_{aa} (∂_a∂_a V + (∂_a V)²) − ∂_b∂_t V − ∂_b V ∂_t V`.
  With `j = 0` this is `StaticRicci.ricci_eq`; with `j` spatial it is the metric of a bundle of
  fibres along `x^j` whose length per unit `x^j` varies across the bundle.
  (`sum_identity` is the finite-sum algebra behind it.)
* `ev_gamma_layer`, `gamma_eq_layer`, `ricci_layer`: if `V` depends on `x^j` alone, the only nonzero
  symbol is `Γ^j_{jj} = ∂_j V` and `R_{bt} = 0`.
-/

namespace Unification.Geometry.SingleRicci
open Matrix Jacobson FrameGramSchmidt
open ConformallyFlat (eφ ev_eφ D_eφ)
open ConformalFRW (δ δ_self δ_ne η_apply eta eta_of_zero eta_of_ne ev_C eta_sq)
noncomputable section
variable {d : ℕ}

/-- **THEOREM**. `∂_i g_{ab} = 2 e^{2f_a} ∂_i f_a η_{ab}` for a diagonal metric. -/
theorem D_diag_g (f : Fin d → Scalar d) (i a b : Fin d) :
    D i ((diagMetric f).g a b) = C 2 * eφ (f a) 2 * D i (f a) * C (minkowskiMatrix d a b) := by
  show D i (eφ (f a) 2 * C (minkowskiMatrix d a b)) = _
  rw [D_mul, D_const, D_eφ]; ring

/-- **THEOREM** (Christoffel symbols of every diagonal metric `diag(η_aa e^{2f_a})`). -/
theorem ev_gamma_diag (f : Fin d → Scalar d) (p : Vec d) (a b c : Fin d) :
    ev p (gamma (diagMetric f) a b c) = δ a c * ev p (D b (f a)) + δ a b * ev p (D c (f a)) -
      eta a * minkowskiMatrix d b c * Real.exp (2 * ev p (f b) - 2 * ev p (f a)) *
        ev p (D a (f b)) := by
  simp only [gamma, firstKind, map_sum, map_mul, map_add, map_sub, D_diag_g, ev_C, ev_eφ]
  rw [Finset.sum_eq_single a]
  · show Real.exp (-2 * ev p (f a)) * minkowskiMatrix d a a * _ = _
    have e1 : Real.exp (-2 * ev p (f a)) * Real.exp (2 * ev p (f a)) = 1 := by
      rw [← Real.exp_add]; simp
    have e2 : Real.exp (-2 * ev p (f a)) * Real.exp (2 * ev p (f b)) =
        Real.exp (2 * ev p (f b) - 2 * ev p (f a)) := by rw [← Real.exp_add]; ring_nf
    have hs := eta_sq a
    rw [η_apply a a, η_apply a c, η_apply a b, δ_self]
    linear_combination (δ a c * ev p (D b (f a)) + δ a b * ev p (D c (f a))) *
      (eta a * eta a * e1 + hs) - eta a * minkowskiMatrix d b c * ev p (D a (f b)) * e2
  · intro e _ he
    show Real.exp (-2 * ev p (f a)) * minkowskiMatrix d a e * _ = 0
    rw [eta_off (Ne.symm he)]; ring
  · simp

section Single
variable {n : ℕ}

/-- **THEOREM** (the finite-sum algebra of `ricci_eq`). For `v_j = 0`, `H_{j·} = 0`, `H` symmetric,
the Ricci contraction of the symbols `G` with derivatives `dG` is the closed form on the right. -/
theorem sum_identity (j : Fin (n + 1)) (v : Fin (n + 1) → ℝ) (H : Fin (n + 1) → Fin (n + 1) → ℝ)
    (E : ℝ) (hv : v j = 0)
    (hH : ∀ i, H j i = 0) (hHs : ∀ i k, H i k = H k i) (b t : Fin (n + 1)) :
    let G : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ := fun a b c => δ a c * δ a j * v b +
      δ a b * δ a j * v c - eta a * (δ b c * eta b) * δ b j * E * v a
    let dG : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ := fun i a b c =>
      δ a c * δ a j * H i b + δ a b * δ a j * H i c -
        eta a * (δ b c * eta b) * δ b j * (2 * E * v i * v a + E * H i a)
    ∑ a, (dG a a t b - dG t a a b + ∑ e, (G a a e * G e t b - G a t e * G e a b)) =
      -(eta j * δ b j * δ t j * E * ∑ a, eta a * (H a a + v a * v a)) - H b t - v b * v t := by
  intro G dG
  have hH' : ∀ i, H i j = 0 := fun i => by rw [hHs]; exact hH i
  have n1 : ∀ k, δ (j.succAbove k) j = 0 := fun k => δ_ne (Fin.succAbove_ne j k)
  have n2 : ∀ k, δ j (j.succAbove k) = 0 := fun k => δ_ne (Fin.succAbove_ne j k).symm
  simp only [G, dG, Fin.sum_univ_succAbove _ j, n1, n2, δ_self, hv, hH, hH']
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul]
  have hs := eta_sq j
  have fin : ∀ {F : Fin n → ℝ}, (∀ x, F x = 0) → ∑ x, F x = 0 := fun h =>
    Finset.sum_eq_zero fun x _ => h x
  rcases eq_or_ne b j with hb | hb <;> rcases eq_or_ne t j with ht | ht
  · rw [hb, ht]
    simp only [δ_self, n1, n2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul,
      Finset.sum_const_zero, hv, hH, hH', Finset.mul_sum]
    rw [← sub_eq_zero]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, neg_zero,
      zero_add, add_zero, sub_zero, zero_sub]
    exact fin fun x => by ring
  · rw [hb]
    simp only [δ_self, n1, n2, δ_ne ht, δ_ne (Ne.symm ht), mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, mul_one, one_mul, Finset.sum_const_zero, hv, hH, hH', Finset.mul_sum]
    rw [← sub_eq_zero]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, neg_zero,
      zero_add, add_zero, sub_zero, zero_sub]
    exact fin fun x => by ring
  · rw [ht]
    simp only [δ_self, n1, n2, δ_ne hb, δ_ne (Ne.symm hb), mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, mul_one, one_mul, Finset.sum_const_zero, hv, hH, hH', Finset.mul_sum]
    rw [← sub_eq_zero]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, neg_zero,
      zero_add, add_zero, sub_zero, zero_sub]
    exact fin fun x => by ring
  · simp only [δ_self, n1, n2, δ_ne hb, δ_ne (Ne.symm hb), δ_ne ht, δ_ne (Ne.symm ht), mul_zero,
      zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul, Finset.sum_const_zero, hv, hH, hH',
      Finset.mul_sum]
    rw [← sub_eq_zero]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, neg_zero,
      zero_add, add_zero, sub_zero, zero_sub]
    rw [hHs t b]; simp only [mul_zero, Finset.sum_const_zero]; ring


/-- The diagonal metric with one exponent: `g = η` except `g_{jj} = η_{jj} e^{2V}`. -/
def singleMetric (j : Fin (n + 1)) (V : Scalar (n + 1)) : Metric (n + 1) :=
  diagMetric fun a => C (δ a j) * V

variable (j : Fin (n + 1)) (V : Scalar (n + 1))

/-- **THEOREM** (the symbols for `∂_j V = 0`). -/
theorem ev_gamma (hV : D j V = 0) (p : Vec (n + 1)) (a b c : Fin (n + 1)) :
    ev p (gamma (singleMetric j V) a b c) =
      δ a c * δ a j * ev p (D b V) + δ a b * δ a j * ev p (D c V) -
        eta a * (δ b c * eta b) * δ b j * Real.exp (2 * ev p V) * ev p (D a V) := by
  rw [singleMetric, ev_gamma_diag]
  simp only [map_mul, D_mul, D_const, zero_mul, zero_add, ev_C, η_apply]
  have h0 : ev p (D j V) = 0 := by rw [hV, map_zero]
  rcases eq_or_ne b j with hb | hb
  · rcases eq_or_ne a j with ha | ha
    · subst hb; subst ha; simp [h0]
    · subst hb; simp [δ_ne ha]
  · simp [δ_ne hb]; ring

/-- **THEOREM**. `ev_gamma` as an identity of smooth functions. -/
theorem gamma_eq (hV : D j V = 0) (a b c : Fin (n + 1)) :
    gamma (singleMetric j V) a b c = C (δ a c * δ a j) * D b V + C (δ a b * δ a j) * D c V -
      C (eta a * (δ b c * eta b) * δ b j) * eφ V 2 * D a V := by
  apply Subtype.ext; funext p
  change ev p (gamma (singleMetric j V) a b c) = ev p (C (δ a c * δ a j) * D b V +
    C (δ a b * δ a j) * D c V - C (eta a * (δ b c * eta b) * δ b j) * eφ V 2 * D a V)
  rw [ev_gamma j V hV]; simp only [map_add, map_sub, map_mul, ev_C, ev_eφ]

/-- **THEOREM**. The derivatives of the symbols for `∂_j V = 0`. -/
theorem D_gamma (hV : D j V = 0) (i a b c : Fin (n + 1)) :
    D i (gamma (singleMetric j V) a b c) = C (δ a c * δ a j) * D i (D b V) +
      C (δ a b * δ a j) * D i (D c V) -
      C (eta a * (δ b c * eta b) * δ b j) * (C 2 * eφ V 2 * D i V * D a V + eφ V 2 * D i (D a V)) := by
  rw [gamma_eq j V hV]
  simp only [map_add, map_sub, D_mul, D_const, D_eφ]; ring

/-- **THEOREM** (the Ricci tensor of a one-exponent diagonal metric). For
`g = η + (e^{2V} − 1) η_{jj} dx^j dx^j` with `∂_j V = 0` (any smooth `V`, any index `j`):
`R_{bt} = −η_{jj} δ_{bj} δ_{tj} e^{2V} ∑_a η_{aa} (∂_a∂_a V + (∂_a V)²) − ∂_b∂_t V − ∂_b V ∂_t V`. -/
theorem ricci_eq (hV : D j V = 0) (p : Vec (n + 1)) (b t : Fin (n + 1)) :
    ev p (ricci (singleMetric j V) b t) =
      -(eta j * δ b j * δ t j * Real.exp (2 * ev p V) *
          ∑ a, eta a * (ev p (D a (D a V)) + ev p (D a V) * ev p (D a V))) -
        ev p (D b (D t V)) - ev p (D b V) * ev p (D t V) := by
  have h0 : ev p (D j V) = 0 := by rw [hV, map_zero]
  have hH : ∀ i, ev p (D j (D i V)) = 0 := fun i => by rw [D_comm, hV, map_zero, map_zero]
  have hHs : ∀ i k, ev p (D i (D k V)) = ev p (D k (D i V)) := fun i k => by rw [D_comm]
  have key := sum_identity j (fun i => ev p (D i V)) (fun i k => ev p (D i (D k V)))
    (Real.exp (2 * ev p V)) h0 hH hHs b t
  simp only at key
  rw [← key]
  simp only [ricci, riemann, map_sum, map_add, map_sub, map_mul, D_gamma j V hV, ev_gamma j V hV,
    ev_C, ev_eφ]

/-! ### Growth uniform across the transverse directions: `V` depends on `x^j` only -/

/-- **THEOREM** (the symbols when `V` depends on `x^j` alone): `Γ^a_{bc} = δ_{aj}δ_{bj}δ_{cj} ∂_j V`. -/
theorem ev_gamma_layer (hV : ∀ a, a ≠ j → D a V = 0) (p : Vec (n + 1)) (a b c : Fin (n + 1)) :
    ev p (gamma (singleMetric j V) a b c) = δ a j * δ b j * δ c j * ev p (D j V) := by
  obtain ⟨v, hvd⟩ : ∃ v, ev p (D j V) = v := ⟨_, rfl⟩
  have hv : ∀ a, ev p (D a V) = δ a j * v := fun a => by
    rcases eq_or_ne a j with rfl | ha
    · rw [δ_self, one_mul, hvd]
    · rw [hV a ha, map_zero, δ_ne ha, zero_mul]
  rw [singleMetric, ev_gamma_diag, hvd]
  simp only [map_mul, D_mul, D_const, zero_mul, zero_add, ev_C, η_apply, hv]
  rcases eq_or_ne a j with rfl | ha
  · rcases eq_or_ne b a with rfl | hb
    · rcases eq_or_ne c b with rfl | hc
      · simp only [δ_self, one_mul, mul_one, sub_self, mul_zero, Real.exp_zero]
        linear_combination (-v) * eta_sq _
      · simp only [δ_self, δ_ne hc, δ_ne (Ne.symm hc)]; ring
    · simp only [δ_self, δ_ne hb, δ_ne (Ne.symm hb)]; ring
  · simp only [δ_ne ha]; ring

/-- **THEOREM**. `ev_gamma_layer` as an identity of smooth functions. -/
theorem gamma_eq_layer (hV : ∀ a, a ≠ j → D a V = 0) (a b c : Fin (n + 1)) :
    gamma (singleMetric j V) a b c = C (δ a j * δ b j * δ c j) * D j V := by
  apply Subtype.ext; funext p
  change ev p (gamma (singleMetric j V) a b c) = ev p (C (δ a j * δ b j * δ c j) * D j V)
  rw [ev_gamma_layer j V hV, map_mul, ev_C]

/-- **THEOREM** (uniform layer growth is flat). If `V` depends on `x^j` alone, the one-exponent
metric has vanishing Ricci tensor. -/
theorem ricci_layer (hV : ∀ a, a ≠ j → D a V = 0) (p : Vec (n + 1)) (b t : Fin (n + 1)) :
    ev p (ricci (singleMetric j V) b t) = 0 := by
  have hH : ∀ i, i ≠ j → ev p (D i (D j V)) = 0 := fun i hi => by
    rw [D_comm, hV i hi, map_zero, map_zero]
  have n1 : ∀ k, δ (j.succAbove k) j = 0 := fun k => δ_ne (Fin.succAbove_ne j k)
  simp only [ricci, riemann, map_sum, map_add, map_sub, map_mul, gamma_eq_layer j V hV, D_mul,
    D_const, zero_mul, zero_add, ev_C, Fin.sum_univ_succAbove _ j, n1, δ_self]
  simp only [mul_zero, zero_mul, add_zero, mul_one, one_mul, sub_self, Finset.sum_const_zero]
  rcases eq_or_ne t j with rfl | ht
  · rw [δ_self]; ring
  · rw [δ_ne ht, hH t ht]; ring

end Single
end
end Unification.Geometry.SingleRicci

#print axioms Unification.Geometry.SingleRicci.D_diag_g
#print axioms Unification.Geometry.SingleRicci.ev_gamma_diag
#print axioms Unification.Geometry.SingleRicci.sum_identity
#print axioms Unification.Geometry.SingleRicci.ev_gamma
#print axioms Unification.Geometry.SingleRicci.gamma_eq
#print axioms Unification.Geometry.SingleRicci.D_gamma
#print axioms Unification.Geometry.SingleRicci.ricci_eq
#print axioms Unification.Geometry.SingleRicci.ev_gamma_layer
#print axioms Unification.Geometry.SingleRicci.gamma_eq_layer
#print axioms Unification.Geometry.SingleRicci.ricci_layer
#print axioms Unification.Geometry.SingleRicci.singleMetric

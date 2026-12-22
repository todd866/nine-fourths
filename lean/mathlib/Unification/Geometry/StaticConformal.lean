import Unification.Geometry.StaticEinstein
import Unification.Geometry.SingleRicci

/-!
# The static Einstein system on conformally flat links: `−e^{2U} (dx⁰)² + e^{2V} |dx|²`

Section AF of `docs/archive/REGISTRATION_HEAT_LOG.md`, steps 1 and 4. AB (`Geometry/StaticEinstein`)
reached flat `h`; here `h = e^{2V} δ` with any `V`, any lapse `N = e^U` (`∂₀U = ∂₀V = 0`), any
number `n` of spatial directions. Everything is computed from `Geometry.gamma`, `Geometry.ricci` and
`Geometry.scalarCurvature` through `SingleRicci.ev_gamma_diag`; nothing is supplied.

**THEOREMS.**
* `ev_gamma`, `gamma_eq`, `ev_D_gamma`: the connection and its derivatives.
* `ricci_sum` (the finite-sum algebra), `ricci_eq`: the Ricci tensor (`ricciJ`):
  `R₀₀ = e^{2U−2V} (ΔU + |∇U|² + (n − 2) ∇U·∇V)`, `R₀ᵢ = 0`,
  `R_{ij} = −∂_i∂_jU − ∂_iU∂_jU + ∂_iU∂_jV + ∂_jU∂_iV − (n − 2)(∂_i∂_jV − ∂_iV∂_jV)
  − δ_{ij}(ΔV + (n − 2)|∇V|² + ∇U·∇V)` (flat `Δ`, `∇`).
* `spatial_trace`, `scalar_eq`: `R = −2 e^{−2V} A + R[h]`, with `A = ΔU + |∇U|² + (n − 2)∇U·∇V`
  (`lapseA`) and `R[h] = −(n − 1) e^{−2V} (2ΔV + (n − 2)|∇V|²)` (`scalarH`).
  `scalarH_eq`: `R[h]` is the library's scalar curvature of `−(dx⁰)² + h`.
  `lapH_eq`: `Δ_h N = e^{−2V}(ΔN + (n − 2)∇V·∇N) = e^{−2V} N A` (`lapH`).
* `einC_00`: `(G + Λg)₀₀ = N² (½ R[h] − Λ)`: the lapse drops out of the time–time component.
* `einstein_iff`: Einstein's equation at a point ⇔ the Hamiltonian constraint `R[h] = 2αρ + 2Λ`
  (`ρ = T₀₀/N²`, `rho`), `α T₀ᵢ = α Tᵢ₀ = 0`, and the space–space equations.
* `lapse_equation`: `(n − 1) Δ_h N = N (α ((n − 2) ρ + tr S) − 2Λ)`, `tr S = h^{ij} T_{ij}`
  (`trS`); `n = 3`, `Λ = 0`, `α = 8πG`: `Δ_h N = 4πG N (ρ + tr S)`.
* `einstein_iff_split` (`n ≥ 1`): Einstein ⇔ Hamiltonian constraint ∧ lapse equation ∧
  `α T₀ᵢ = α Tᵢ₀ = 0` ∧ the trace-free space–space equation (`TraceFree`).
* AB recovered with `V = 0`: `confStatic_zero` (the metric is `staticOf U`), `lapH_zero`,
  `lapseEqH_zero_iff` (AB's `LapseEq`), `energy_density_zero` (AB's `energy_density_flat`).
* `div_fluid`, `div_fluid_zero`, `tov_iff`: for a perfect fluid at rest (`fluid`: `T₀₀ = N²ρ`,
  `T_{ij} = P h_{ij}`), `∇^a T_{aj} = ∂_j P + (ρ + P) ∂_j U`: conservation is exactly
  `∇P = −(ρ + P) ∇ln N` (Tolman–Oppenheimer–Volkoff), for every `V`. `static_dust_iff`: with
  `P = 0`, conservation ⇔ `ρ ∂_j U = 0`. `rho_fluid`, `trS_fluid`: `ρ` and `tr S = nP`.
-/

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

omit hU hV in
theorem sum_succ_of_zero (w : Fin (n + 1) → ℝ) (h0 : w 0 = 0) : ∑ a, w a = ∑ i : Fin n, w i.succ := by
  rw [Fin.sum_univ_succ, h0, zero_add]

/-! ## The static quantities at a point -/

omit hU hV in
/-- `A = ΔU + |∇U|² + (n − 2) ∇U·∇V` (flat derivatives): `R₀₀ = e^{2U−2V} A`, `Δ_h N = e^{−2V} N A`. -/
def lapseA (U V : Scalar (n + 1)) (p : Vec (n + 1)) : ℝ :=
  ∑ a, j2 U p a a + ∑ a, j1 U p a * j1 U p a + ((n : ℝ) - 2) * ∑ a, j1 U p a * j1 V p a

omit hU hV in
/-- The scalar curvature of `h = e^{2V} δ` in `n` dimensions:
`R[h] = −(n − 1) e^{−2V} (2 ΔV + (n − 2) |∇V|²)`. `scalarH_eq` identifies it with the library's
scalar curvature of `−(dx⁰)² + h`. -/
def scalarH (V : Scalar (n + 1)) (p : Vec (n + 1)) : ℝ :=
  -((n : ℝ) - 1) * Real.exp (-2 * ev p V) *
    (2 * ∑ a, j2 V p a a + ((n : ℝ) - 2) * ∑ a, j1 V p a * j1 V p a)

omit hU hV in
/-- The Laplacian of `N = e^U` in `h = e^{2V} δ`: `Δ_h N = e^{−2V} (ΔN + (n − 2) ∇V·∇N)`. -/
def lapH (U V : Scalar (n + 1)) (p : Vec (n + 1)) : ℝ :=
  Real.exp (-2 * ev p V) * (∑ a, ev p (D a (D a (StaticEinstein.lapse U))) +
    ((n : ℝ) - 2) * ∑ a, j1 V p a * ev p (D a (StaticEinstein.lapse U)))

omit hU hV in
theorem lapH_eq (p : Vec (n + 1)) :
    lapH U V p = Real.exp (-2 * ev p V) * ev p (StaticEinstein.lapse U) * lapseA U V p := by
  have h1 : ∑ a, ev p (D a (D a (StaticEinstein.lapse U))) = ev p (StaticEinstein.lapse U) *
      (∑ a, j2 U p a a + ∑ a, j1 U p a * j1 U p a) := by
    simp only [StaticEinstein.ev_DD_lapse, Finset.mul_sum, ← Finset.sum_add_distrib, mul_add, j1, j2]
  have h2 : ∑ a, j1 V p a * ev p (D a (StaticEinstein.lapse U)) = ev p (StaticEinstein.lapse U) *
      ∑ a, j1 U p a * j1 V p a := by
    simp only [StaticEinstein.D_lapse, map_mul, Finset.mul_sum, j1]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [lapH, lapseA, h1, h2]; ring

theorem ricci_00 (p : Vec (n + 1)) :
    ev p (ricci (confStatic U V) 0 0) = ratio U V p * lapseA U V p := by
  rw [ricci_eq hU hV, ricciJ, lapseA]; simp

theorem ricci_0s (p : Vec (n + 1)) (j : Fin n) : ev p (ricci (confStatic U V) 0 j.succ) = 0 := by
  rw [ricci_eq hU hV, ricciJ]; simp [δ_ne (Fin.succ_ne_zero j)]

theorem ricci_s0 (p : Vec (n + 1)) (i : Fin n) : ev p (ricci (confStatic U V) i.succ 0) = 0 := by
  rw [ricci_eq hU hV, ricciJ]; simp [δ_ne (Fin.succ_ne_zero i)]

/-- **THEOREM** (the spatial trace). `Σᵢ R_{ii} = e^{2V} R[h] − A`. -/
theorem spatial_trace (p : Vec (n + 1)) :
    ∑ i : Fin n, ev p (ricci (confStatic U V) i.succ i.succ) =
      Real.exp (2 * ev p V) * scalarH V p - lapseA U V p := by
  have hu0 : j1 U p 0 = 0 := by simp [j1, hU]
  have hv0 : j1 V p 0 = 0 := by simp [j1, hV]
  have hU0 : j2 U p 0 0 = 0 := by simp [j2, hU]
  have hV0 : j2 V p 0 0 = 0 := by simp [j2, hV]
  have e : Real.exp (2 * ev p V) * Real.exp (-2 * ev p V) = 1 := by
    rw [← Real.exp_add]; simp
  simp only [ricci_eq hU hV, ricciJ, δ_ne (Fin.succ_ne_zero _), δ_self, scalarH, lapseA]
  rw [sum_succ_of_zero (fun a => j2 U p a a) hU0, sum_succ_of_zero (fun a => j2 V p a a) hV0,
    sum_succ_of_zero (fun a => j1 U p a * j1 U p a) (by simp [hu0]),
    sum_succ_of_zero (fun a => j1 V p a * j1 V p a) (by simp [hv0]),
    sum_succ_of_zero (fun a => j1 U p a * j1 V p a) (by simp [hu0])]
  simp only [mul_zero, zero_mul, sub_zero, one_mul, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have e2 : Real.exp (2 * ev p V) * (-((n : ℝ) - 1) * Real.exp (-2 * ev p V) *
      (2 * ∑ i : Fin n, j2 V p i.succ i.succ + ((n : ℝ) - 2) *
        ∑ i : Fin n, j1 V p i.succ * j1 V p i.succ)) =
      -((n : ℝ) - 1) * (2 * ∑ i : Fin n, j2 V p i.succ i.succ + ((n : ℝ) - 2) *
        ∑ i : Fin n, j1 V p i.succ * j1 V p i.succ) := by
    linear_combination (-((n : ℝ) - 1) * (2 * ∑ i : Fin n, j2 V p i.succ i.succ + ((n : ℝ) - 2) *
        ∑ i : Fin n, j1 V p i.succ * j1 V p i.succ)) * e
  rw [e2]
  ring

omit hU hV in
theorem ev_inv (p : Vec (n + 1)) (a b : Fin (n + 1)) :
    ev p ((confStatic U V).inv a b) =
      Real.exp (-2 * ev p ((Fin.cons U fun _ => V : Fin (n + 1) → Scalar (n + 1)) a)) *
        minkowskiMatrix (n + 1) a b := rfl

omit hU hV in
theorem ev_g (p : Vec (n + 1)) (a b : Fin (n + 1)) :
    ev p ((confStatic U V).g a b) =
      Real.exp (2 * ev p ((Fin.cons U fun _ => V : Fin (n + 1) → Scalar (n + 1)) a)) *
        minkowskiMatrix (n + 1) a b := rfl

/-- **THEOREM** (the scalar curvature). `R = −2 e^{−2V} A + R[h]`. -/
theorem scalar_eq (p : Vec (n + 1)) :
    ev p (scalarCurvature (confStatic U V)) = -2 * Real.exp (-2 * ev p V) * lapseA U V p +
      scalarH V p := by
  unfold scalarCurvature
  simp only [map_sum, map_mul]
  simp only [ev_inv, η_apply, Fin.sum_univ_succ (n := n), Fin.cons_zero,
    Fin.cons_succ, δ_self, δ_ne (Fin.succ_ne_zero _), δ_ne (Fin.succ_ne_zero _).symm,
    ricci_0s hU hV, ricci_s0 hU hV, ricci_00 hU hV, mul_zero, zero_mul, add_zero, zero_add,
    eta_of_zero, eta_of_ne (Fin.succ_ne_zero _), StaticEinstein.δ_succ, Finset.sum_const_zero]
  have hcol : ∀ i : Fin n, ∑ j : Fin n, Real.exp (-2 * ev p V) * (δ i j * 1) *
      ev p (ricci (confStatic U V) i.succ j.succ) =
      Real.exp (-2 * ev p V) * ev p (ricci (confStatic U V) i.succ i.succ) := fun i => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [δ_ne (Ne.symm hj)]
    · simp
  rw [Finset.sum_congr rfl fun i _ => hcol i, ← Finset.mul_sum, spatial_trace hU hV, ratio]
  have e1 : Real.exp (-2 * ev p U) * Real.exp (2 * (ev p U - ev p V)) = Real.exp (-2 * ev p V) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-2 * ev p V) * Real.exp (2 * ev p V) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (-1 : ℝ) * lapseA U V p * e1 + scalarH V p * e2

/-! ## The Einstein equations of the static system -/

omit hU hV in
/-- The entry `(a, b)` of `Ric − ½ R g + Λ g` at `p`. -/
def einC (U V : Scalar (n + 1)) (Λ : ℝ) (p : Vec (n + 1)) (a b : Fin (n + 1)) : ℝ :=
  ev p (ricci (confStatic U V) a b) - 1 / 2 * ev p (scalarCurvature (confStatic U V)) *
    ev p ((confStatic U V).g a b) + Λ * ev p ((confStatic U V).g a b)

omit hU hV in
theorem lapse_sq (p : Vec (n + 1)) :
    ev p (StaticEinstein.lapse U) ^ 2 = Real.exp (2 * ev p U) := by
  rw [StaticEinstein.ev_lapse, ← Real.exp_nat_mul]; ring_nf

/-- **THEOREM** (the time–time component is the slice's curvature). `G₀₀ + Λ g₀₀ = N² (½ R[h] − Λ)`:
the lapse drops out. -/
theorem einC_00 (Λ : ℝ) (p : Vec (n + 1)) :
    einC U V Λ p 0 0 = ev p (StaticEinstein.lapse U) ^ 2 * (1 / 2 * scalarH V p - Λ) := by
  simp only [einC, ricci_00 hU hV, scalar_eq hU hV, ev_g, Fin.cons_zero, η_apply, δ_self,
    eta_of_zero, lapse_sq, ratio]
  have e1 : Real.exp (2 * (ev p U - ev p V)) = Real.exp (2 * ev p U) * Real.exp (-2 * ev p V) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1]; ring

theorem einC_0s (Λ : ℝ) (p : Vec (n + 1)) (j : Fin n) : einC U V Λ p 0 j.succ = 0 := by
  simp [einC, ricci_0s hU hV, ev_g, η_apply, δ_ne (Fin.succ_ne_zero j).symm]

theorem einC_s0 (Λ : ℝ) (p : Vec (n + 1)) (i : Fin n) : einC U V Λ p i.succ 0 = 0 := by
  simp [einC, ricci_s0 hU hV, ev_g, η_apply, δ_ne (Fin.succ_ne_zero i)]

omit hU hV in
theorem einC_ss (Λ : ℝ) (p : Vec (n + 1)) (i j : Fin n) :
    einC U V Λ p i.succ j.succ = ev p (ricci (confStatic U V) i.succ j.succ) +
      (Λ - 1 / 2 * ev p (scalarCurvature (confStatic U V))) * Real.exp (2 * ev p V) * δ i j := by
  simp only [einC, ev_g, Fin.cons_succ, η_apply, StaticEinstein.δ_succ,
    eta_of_ne (Fin.succ_ne_zero _)]
  ring

/-- **THEOREM** (the spatial trace of the Einstein tensor).
`Σᵢ (G + Λ g)_{ii} = (n − 1) A + e^{2V} ((1 − n/2) R[h] + n Λ)`. -/
theorem trace_einC (Λ : ℝ) (p : Vec (n + 1)) :
    ∑ i : Fin n, einC U V Λ p i.succ i.succ = ((n : ℝ) - 1) * lapseA U V p +
      Real.exp (2 * ev p V) * ((1 - (n : ℝ) / 2) * scalarH V p + n * Λ) := by
  simp only [einC_ss, δ_self, mul_one, Finset.sum_add_distrib, spatial_trace hU hV,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, scalar_eq hU hV]
  have e2 : Real.exp (2 * ev p V) * Real.exp (-2 * ev p V) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination ((n : ℝ) * lapseA U V p) * e2

/-- The energy density the record at rest reads, `ρ = T₀₀/N²`. -/
def rho (U : Scalar (n + 1)) (T : Tensor (n + 1)) (p : Vec (n + 1)) : ℝ :=
  ev p (T 0 0) / ev p (StaticEinstein.lapse U) ^ 2

/-- The trace of the stresses in `h`, `tr S = h^{ij} T_{ij} = e^{−2V} Σᵢ Tᵢᵢ`. -/
def trS (V : Scalar (n + 1)) (T : Tensor (n + 1)) (p : Vec (n + 1)) : ℝ :=
  Real.exp (-2 * ev p V) * ∑ i : Fin n, ev p (T i.succ i.succ)

/-- Einstein's equation `Ric − ½ R g + Λ g = α T` at `p`, as a matrix identity. -/
def Einstein (U V : Scalar (n + 1)) (T : Tensor (n + 1)) (Λ α : ℝ) (p : Vec (n + 1)) : Prop :=
  atPoint p (ricci (confStatic U V)) -
      ((1 / 2 : ℝ) * ev p (scalarCurvature (confStatic U V))) • atPoint p (confStatic U V).g +
        Λ • atPoint p (confStatic U V).g = α • atPoint p T

/-- **THEOREM** (the static system, componentwise). At `p`, Einstein's equation holds exactly when
* (Hamiltonian constraint) `R[h] = 2α ρ + 2Λ`, `ρ = T₀₀/N²`;
* `α T₀ⱼ = α Tᵢ₀ = 0`;
* (space–space) `(G + Λ g)_{ij} = α T_{ij}`. -/
theorem einstein_iff (T : Tensor (n + 1)) (Λ α : ℝ) (p : Vec (n + 1)) :
    Einstein U V T Λ α p ↔
      scalarH V p = 2 * α * rho U T p + 2 * Λ ∧
        (∀ j : Fin n, α * ev p (T 0 j.succ) = 0) ∧ (∀ i : Fin n, α * ev p (T i.succ 0) = 0) ∧
        ∀ i j : Fin n, einC U V Λ p i.succ j.succ = α * ev p (T i.succ j.succ) := by
  unfold Einstein
  rw [← Matrix.ext_iff]
  have key : ∀ a b, (atPoint p (ricci (confStatic U V)) -
        ((1 / 2 : ℝ) * ev p (scalarCurvature (confStatic U V))) • atPoint p (confStatic U V).g +
          Λ • atPoint p (confStatic U V).g) a b = einC U V Λ p a b := fun a b => by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, atPoint, einC]
  simp only [key, Matrix.smul_apply, smul_eq_mul, atPoint]
  have hN := (StaticEinstein.lapse_pos U p).ne'
  have ham : einC U V Λ p 0 0 = α * ev p (T 0 0) ↔ scalarH V p = 2 * α * rho U T p + 2 * Λ := by
    rw [einC_00 hU hV, rho]
    constructor
    · intro h; field_simp; linear_combination 2 * h
    · intro h; rw [h]; field_simp; ring
  constructor
  · intro h
    exact ⟨ham.1 (h 0 0), fun j => by rw [← h 0 j.succ, einC_0s hU hV],
      fun i => by rw [← h i.succ 0, einC_s0 hU hV], fun i j => h i.succ j.succ⟩
  · rintro ⟨h00, h0s, hs0, hss⟩ a b
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · exact ham.2 h00
    · rw [einC_0s hU hV, h0s j]
    · rw [einC_s0 hU hV, hs0 i]
    · exact hss i j

/-- **THEOREM** (the lapse equation on curved `h`). Einstein's equation at `p` gives
`(n − 1) Δ_h N = N (α ((n − 2) ρ + tr S) − 2Λ)`, with `Δ_h` the Laplacian of `h = e^{2V} δ` and
`tr S = h^{ij} T_{ij}`. For `n = 3`, `Λ = 0`, `α = 8πG`: `Δ_h N = 4πG N (ρ + tr S)`. -/
theorem lapse_equation {T : Tensor (n + 1)} {Λ α : ℝ} {p : Vec (n + 1)}
    (h : Einstein U V T Λ α p) :
    ((n : ℝ) - 1) * lapH U V p = ev p (StaticEinstein.lapse U) *
      (α * (((n : ℝ) - 2) * rho U T p + trS V T p) - 2 * Λ) := by
  obtain ⟨hH, -, -, hss⟩ := (einstein_iff hU hV T Λ α p).1 h
  have htr := trace_einC hU hV Λ p
  rw [Finset.sum_congr rfl fun i _ => hss i i, ← Finset.mul_sum] at htr
  rw [lapH_eq, trS]
  have e2 : Real.exp (-2 * ev p V) * Real.exp (2 * ev p V) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hH] at htr
  linear_combination (-(ev p (StaticEinstein.lapse U) * Real.exp (-2 * ev p V))) * htr -
    ev p (StaticEinstein.lapse U) * ((1 - (n : ℝ) / 2) * (2 * α * rho U T p + 2 * Λ) + n * Λ) * e2

/-- The lapse equation at `p`: `(n − 1) Δ_h N = N (α ((n − 2) ρ + tr S) − 2Λ)`. -/
def LapseEqH (U V : Scalar (n + 1)) (T : Tensor (n + 1)) (Λ α : ℝ) (p : Vec (n + 1)) : Prop :=
  ((n : ℝ) - 1) * lapH U V p = ev p (StaticEinstein.lapse U) *
    (α * (((n : ℝ) - 2) * rho U T p + trS V T p) - 2 * Λ)

/-- The trace-free part of the space–space equation at `p`. -/
def TraceFree (U V : Scalar (n + 1)) (T : Tensor (n + 1)) (Λ α : ℝ) (p : Vec (n + 1)) : Prop :=
  ∀ i j : Fin n, einC U V Λ p i.succ j.succ - δ i j / n * ∑ k : Fin n, einC U V Λ p k.succ k.succ =
    α * (ev p (T i.succ j.succ) - δ i j / n * ∑ k : Fin n, ev p (T k.succ k.succ))

/-- **THEOREM** (the static system as four statements, `n ≥ 1`). Einstein's equation at `p` holds
exactly when: the Hamiltonian constraint `R[h] = 2αρ + 2Λ` (a statement about `h` alone, given `ρ`);
the lapse equation `(n − 1) Δ_h N = N (α((n − 2)ρ + tr S) − 2Λ)`; `α T₀ᵢ = α Tᵢ₀ = 0`; and the
trace-free space–space equation. -/
theorem einstein_iff_split (hn : n ≠ 0) (T : Tensor (n + 1)) (Λ α : ℝ) (p : Vec (n + 1)) :
    Einstein U V T Λ α p ↔
      scalarH V p = 2 * α * rho U T p + 2 * Λ ∧ LapseEqH U V T Λ α p ∧
        (∀ j : Fin n, α * ev p (T 0 j.succ) = 0) ∧ (∀ i : Fin n, α * ev p (T i.succ 0) = 0) ∧
        TraceFree U V T Λ α p := by
  rw [einstein_iff hU hV]
  have hN := (StaticEinstein.lapse_pos U p).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  constructor
  · rintro ⟨hH, h0s, hs0, hss⟩
    refine ⟨hH, ?_, h0s, hs0, fun i j => ?_⟩
    · exact lapse_equation hU hV ((einstein_iff hU hV T Λ α p).2 ⟨hH, h0s, hs0, hss⟩)
    · simp only [hss, ← Finset.mul_sum]; ring
  · rintro ⟨hH, hL, h0s, hs0, hTF⟩
    refine ⟨hH, h0s, hs0, ?_⟩
    have e2 : Real.exp (-2 * ev p V) * Real.exp (2 * ev p V) = 1 := by
      rw [← Real.exp_add]; simp
    have hE := (Real.exp_pos (-2 * ev p V)).ne'
    have hA : ((n : ℝ) - 1) * lapseA U V p = Real.exp (2 * ev p V) *
        (α * ((n : ℝ) - 2) * rho U T p - 2 * Λ) + α * ∑ k : Fin n, ev p (T k.succ k.succ) := by
      apply mul_left_cancel₀ (mul_ne_zero hN hE)
      rw [LapseEqH, lapH_eq, trS] at hL
      linear_combination hL - ev p (StaticEinstein.lapse U) *
        (α * ((n : ℝ) - 2) * rho U T p - 2 * Λ) * e2
    have hsum : ∑ k : Fin n, einC U V Λ p k.succ k.succ = α * ∑ k : Fin n, ev p (T k.succ k.succ) := by
      rw [trace_einC hU hV, hH, hA]; ring
    intro i j
    have := hTF i j
    rw [hsum] at this
    linear_combination this

end

/-! ## Flat links (`V = 0`) is section AB; `R[h]` is the library's scalar curvature of `−(dx⁰)² + h` -/

section Reduction

variable {U V : Scalar (n + 1)}

/-- **THEOREM**. With `V = 0` the metric is AB's `staticOf U`. -/
theorem confStatic_zero (U : Scalar (n + 1)) : confStatic U 0 = StaticRicci.staticOf U := by
  unfold confStatic StaticRicci.staticOf
  congr 1
  funext a
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
  · simp
  · simp [Pi.single_apply, Fin.succ_ne_zero]

theorem j1_zero (p : Vec (n + 1)) (a : Fin (n + 1)) : j1 (0 : Scalar (n + 1)) p a = 0 := by
  simp [j1]

theorem j2_zero (p : Vec (n + 1)) (a b : Fin (n + 1)) : j2 (0 : Scalar (n + 1)) p a b = 0 := by
  simp [j2]

theorem scalarH_zero (p : Vec (n + 1)) : scalarH (0 : Scalar (n + 1)) p = 0 := by
  simp [scalarH, j1_zero, j2_zero]

/-- **THEOREM**. `Δ_h N` with `V = 0` is AB's flat `ΔN`. -/
theorem lapH_zero (hU : D 0 U = 0) (p : Vec (n + 1)) :
    lapH U 0 p = StaticEinstein.lap (StaticEinstein.lapse U) p := by
  have h0 : ev p (D 0 (D 0 (StaticEinstein.lapse U))) = 0 := by
    rw [StaticEinstein.ev_DD_lapse]; simp [hU]
  simp only [lapH, j1_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, map_zero,
    mul_zero, Real.exp_zero, one_mul, StaticEinstein.lap]
  exact sum_succ_of_zero (fun a => ev p (D a (D a (StaticEinstein.lapse U)))) h0

/-- **THEOREM** (AB recovered). With flat links the lapse equation is AB's `LapseEq`. -/
theorem lapseEqH_zero_iff (hU : D 0 U = 0) (T : Tensor (n + 1)) (Λ α : ℝ) (p : Vec (n + 1)) :
    LapseEqH U 0 T Λ α p ↔ StaticEinstein.LapseEq n (StaticEinstein.lap (StaticEinstein.lapse U) p)
      (ev p (StaticEinstein.lapse U)) (rho U T p) (∑ i : Fin n, ev p (T i.succ i.succ)) Λ α := by
  simp [LapseEqH, StaticEinstein.LapseEq, lapH_zero hU, trS]

/-- **THEOREM** (AB's `energy_density_flat` recovered). With flat links the Hamiltonian constraint
reads `α ρ = −Λ`. -/
theorem energy_density_zero (hU : D 0 U = 0) {T : Tensor (n + 1)} {Λ α : ℝ} {p : Vec (n + 1)}
    (h : Einstein U 0 T Λ α p) : α * rho U T p = -Λ := by
  have := ((einstein_iff hU (map_zero _) T Λ α p).1 h).1
  rw [scalarH_zero] at this
  linarith

/-- **THEOREM** (`R[h]` is computed by the library). `scalarH V` is the scalar curvature of
`−(dx⁰)² + e^{2V} |dx|²`, computed from `Geometry.scalarCurvature`. -/
theorem scalarH_eq (hV : D 0 V = 0) (p : Vec (n + 1)) :
    scalarH V p = ev p (scalarCurvature (confStatic 0 V)) := by
  rw [scalar_eq (map_zero _) hV, lapseA]
  simp [j1_zero, j2_zero]

end Reduction

/-! ## Static matter: conservation is the Tolman–Oppenheimer–Volkoff condition -/

section Fluid

variable {U V : Scalar (n + 1)}

/-- A perfect fluid at rest in `confStatic U V`: energy density `ρ` and pressure `P` as the record at
rest reads them, `T₀₀ = N² ρ`, `T_{ij} = P h_{ij} = e^{2V} P δ_{ij}`, `T₀ᵢ = 0`. -/
noncomputable def fluid (U V ρ P : Scalar (n + 1)) : Tensor (n + 1) := fun a b =>
  C (δ a 0 * δ b 0) * eφ U 2 * ρ + C ((1 - δ a 0) * δ a b) * eφ V 2 * P

theorem exp_split (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
  rw [← Real.exp_nat_mul]; ring_nf

theorem exp_split_neg (x : ℝ) : Real.exp (-2 * x) = (Real.exp x ^ 2)⁻¹ := by
  rw [← exp_split, ← Real.exp_neg]; ring_nf

theorem ratio_eq (p : Vec (n + 1)) :
    ratio U V p = Real.exp (ev p U) ^ 2 / Real.exp (ev p V) ^ 2 := by
  rw [ratio, mul_sub, Real.exp_sub, exp_split, exp_split]

variable (hU : D 0 U = 0) (hV : D 0 V = 0)
include hU hV

/-- **THEOREM** (conservation of static matter is hydrostatic equilibrium). For the fluid at rest,
the spatial components of `∇^a T_{ab}`, computed from the Levi-Civita connection of
`confStatic U V`, are `∂_j P + (ρ + P) ∂_j U`. With `N = e^U`: conservation is exactly
`∇P = −(ρ + P) ∇ln N` (Tolman–Oppenheimer–Volkoff), for every `V`. -/
theorem div_fluid (ρ P : Scalar (n + 1)) (hρ : D 0 ρ = 0) (hP : D 0 P = 0) (p : Vec (n + 1))
    (j : Fin n) :
    ev p (divTensor (confStatic U V) (fluid U V ρ P) j.succ) =
      j1 P p j.succ + (ev p ρ + ev p P) * j1 U p j.succ := by
  have hu0 : j1 U p 0 = 0 := by simp [j1, hU]
  have hv0 : j1 V p 0 = 0 := by simp [j1, hV]
  have hr0 : ev p (D 0 ρ) = 0 := by simp [hρ]
  have hp0 : ev p (D 0 P) = 0 := by simp [hP]
  simp only [divTensor, fluid, map_sum, map_sub, map_add, map_mul, D_mul, D_const, D_eφ, ev_C,
    ev_eφ, zero_mul, zero_add, add_zero, ev_inv, ev_gamma hU hV, Gs, η_apply]
  simp only [Fin.sum_univ_succ, δ, Fin.succ_inj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
    ite_true, ite_false, hu0, hv0, hr0, hp0, Fin.cons_zero, Fin.cons_succ, ite_mul, mul_ite,
    one_mul, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add, sub_self,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.sum_ite_irrel, Finset.sum_const_zero, neg_zero, mul_one]
  simp only [eta_of_zero, eta_of_ne (Fin.succ_ne_zero _), ite_mul, mul_ite, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_zero, mul_one, one_mul, Finset.sum_const_zero]
  simp only [ratio_eq, exp_split, exp_split_neg, j1]
  have h1 := Real.exp_pos (ev p U)
  have h2 := Real.exp_pos (ev p V)
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx, Ne.symm hx]) (by simp)]
  simp only [ite_true]
  field_simp
  ring

/-- **THEOREM** (the time component vanishes). -/
theorem div_fluid_zero (ρ P : Scalar (n + 1)) (hρ : D 0 ρ = 0) (hP : D 0 P = 0) (p : Vec (n + 1)) :
    ev p (divTensor (confStatic U V) (fluid U V ρ P) 0) = 0 := by
  have hu0 : j1 U p 0 = 0 := by simp [j1, hU]
  have hv0 : j1 V p 0 = 0 := by simp [j1, hV]
  have hr0 : ev p (D 0 ρ) = 0 := by simp [hρ]
  have hp0 : ev p (D 0 P) = 0 := by simp [hP]
  have hU0 : ev p (D 0 U) = 0 := by simp [hU]
  have hV0 : ev p (D 0 V) = 0 := by simp [hV]
  simp only [divTensor, fluid, map_sum, map_sub, map_add, map_mul, D_mul, D_const, D_eφ, ev_C,
    ev_eφ, zero_mul, zero_add, add_zero, ev_inv, ev_gamma hU hV, Gs, η_apply]
  simp only [Fin.sum_univ_succ, δ, Fin.succ_inj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
    ite_true, ite_false, hu0, hv0, hr0, hp0, hU0, hV0, Fin.cons_zero, Fin.cons_succ, ite_mul, mul_ite,
    one_mul, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add, sub_self,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.sum_ite_irrel, Finset.sum_const_zero, neg_zero, mul_one]

end Fluid

section FluidReading

variable {U V : Scalar (n + 1)}

/-- **THEOREM** (TOV as conservation). The fluid at rest is conserved in the direction `j` exactly
when `∂_j P = −(ρ + P) ∂_j U`. -/
theorem tov_iff (hU : D 0 U = 0) (hV : D 0 V = 0) (ρ P : Scalar (n + 1)) (hρ : D 0 ρ = 0)
    (hP : D 0 P = 0) (p : Vec (n + 1)) (j : Fin n) :
    ev p (divTensor (confStatic U V) (fluid U V ρ P) j.succ) = 0 ↔
      j1 P p j.succ = -(ev p ρ + ev p P) * j1 U p j.succ := by
  rw [div_fluid hU hV ρ P hρ hP]
  constructor <;> intro h <;> linarith

/-- **THEOREM** (matter without stress is static only at a uniform clock rate). With `P = 0` the
fluid at rest is conserved in the direction `j` exactly when `ρ ∂_j U = 0`: where `ρ ≠ 0`, the
lapse cannot vary. -/
theorem static_dust_iff (hU : D 0 U = 0) (hV : D 0 V = 0) (ρ : Scalar (n + 1)) (hρ : D 0 ρ = 0)
    (p : Vec (n + 1)) (j : Fin n) :
    ev p (divTensor (confStatic U V) (fluid U V ρ 0) j.succ) = 0 ↔ ev p ρ * j1 U p j.succ = 0 := by
  rw [div_fluid hU hV ρ 0 hρ (map_zero _)]
  simp [j1]

theorem rho_fluid (ρ P : Scalar (n + 1)) (p : Vec (n + 1)) : rho U (fluid U V ρ P) p = ev p ρ := by
  have hN := (StaticEinstein.lapse_pos U p).ne'
  simp only [rho, fluid, map_add, map_mul, ev_C, ev_eφ, δ_self]
  rw [lapse_sq]; field_simp; ring

theorem trS_fluid (ρ P : Scalar (n + 1)) (p : Vec (n + 1)) :
    trS V (fluid U V ρ P) p = n * ev p P := by
  simp only [trS, fluid, map_add, map_mul, ev_C, ev_eφ, δ_self, δ_ne (Fin.succ_ne_zero _),
    mul_zero, zero_mul, zero_add, sub_zero, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have e2 : Real.exp (-2 * ev p V) * Real.exp (2 * ev p V) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination ((n : ℝ) * ev p P) * e2

end FluidReading

#print axioms Unification.Geometry.StaticConformal.confStatic
#print axioms Unification.Geometry.StaticConformal.j1
#print axioms Unification.Geometry.StaticConformal.j2
#print axioms Unification.Geometry.StaticConformal.Gs
#print axioms Unification.Geometry.StaticConformal.dGs
#print axioms Unification.Geometry.StaticConformal.ricciJ
#print axioms Unification.Geometry.StaticConformal.ricci_sum
#print axioms Unification.Geometry.StaticConformal.ratio
#print axioms Unification.Geometry.StaticConformal.ev_D_cons
#print axioms Unification.Geometry.StaticConformal.ev_gamma
#print axioms Unification.Geometry.StaticConformal.gamma_eq
#print axioms Unification.Geometry.StaticConformal.ev_D_gamma
#print axioms Unification.Geometry.StaticConformal.ricci_eq
#print axioms Unification.Geometry.StaticConformal.sum_succ_of_zero
#print axioms Unification.Geometry.StaticConformal.lapseA
#print axioms Unification.Geometry.StaticConformal.scalarH
#print axioms Unification.Geometry.StaticConformal.lapH
#print axioms Unification.Geometry.StaticConformal.lapH_eq
#print axioms Unification.Geometry.StaticConformal.ricci_00
#print axioms Unification.Geometry.StaticConformal.ricci_0s
#print axioms Unification.Geometry.StaticConformal.ricci_s0
#print axioms Unification.Geometry.StaticConformal.spatial_trace
#print axioms Unification.Geometry.StaticConformal.ev_inv
#print axioms Unification.Geometry.StaticConformal.ev_g
#print axioms Unification.Geometry.StaticConformal.scalar_eq
#print axioms Unification.Geometry.StaticConformal.einC
#print axioms Unification.Geometry.StaticConformal.lapse_sq
#print axioms Unification.Geometry.StaticConformal.einC_00
#print axioms Unification.Geometry.StaticConformal.einC_0s
#print axioms Unification.Geometry.StaticConformal.einC_s0
#print axioms Unification.Geometry.StaticConformal.einC_ss
#print axioms Unification.Geometry.StaticConformal.trace_einC
#print axioms Unification.Geometry.StaticConformal.rho
#print axioms Unification.Geometry.StaticConformal.trS
#print axioms Unification.Geometry.StaticConformal.Einstein
#print axioms Unification.Geometry.StaticConformal.einstein_iff
#print axioms Unification.Geometry.StaticConformal.lapse_equation
#print axioms Unification.Geometry.StaticConformal.LapseEqH
#print axioms Unification.Geometry.StaticConformal.TraceFree
#print axioms Unification.Geometry.StaticConformal.einstein_iff_split
#print axioms Unification.Geometry.StaticConformal.confStatic_zero
#print axioms Unification.Geometry.StaticConformal.j1_zero
#print axioms Unification.Geometry.StaticConformal.j2_zero
#print axioms Unification.Geometry.StaticConformal.scalarH_zero
#print axioms Unification.Geometry.StaticConformal.lapH_zero
#print axioms Unification.Geometry.StaticConformal.lapseEqH_zero_iff
#print axioms Unification.Geometry.StaticConformal.energy_density_zero
#print axioms Unification.Geometry.StaticConformal.scalarH_eq
#print axioms Unification.Geometry.StaticConformal.fluid
#print axioms Unification.Geometry.StaticConformal.exp_split
#print axioms Unification.Geometry.StaticConformal.exp_split_neg
#print axioms Unification.Geometry.StaticConformal.ratio_eq
#print axioms Unification.Geometry.StaticConformal.div_fluid
#print axioms Unification.Geometry.StaticConformal.div_fluid_zero
#print axioms Unification.Geometry.StaticConformal.tov_iff
#print axioms Unification.Geometry.StaticConformal.static_dust_iff
#print axioms Unification.Geometry.StaticConformal.rho_fluid
#print axioms Unification.Geometry.StaticConformal.trS_fluid

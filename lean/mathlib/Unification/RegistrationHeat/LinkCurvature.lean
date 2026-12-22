import Unification.RegistrationHeat.LapseRate
import Unification.Geometry.StaticSchwarzschild

/-!
# Energy density is link curvature; the lapse is the count ratio

Section AF of `docs/archive/REGISTRATION_HEAT_LOG.md`, steps 2, 3, 4 and 5: the programme's reading
of `Geometry/StaticConformal`, `Geometry/StaticWitness` and `Geometry/StaticSchwarzschild`.

Premise 18: "The spatial portion of spacetime is energy being swapped around in a mode of
oscillation that does not leave a record." Section W reads `h` off the counts of exchange links.
Premise 1: "Clock rates depend on mass and energy." Section AB reads `N` as the ratio of a record's
count to a reference count.

**§1 One system.** `ConformalLinks` (NAMED HYPOTHESIS): isotropic links with count `e^{2V}` per unit
coordinate area and record counts in ratio `e^U`. `toLinkLapse`, `metric_eq` (THEOREM): AB's
assembly of the two is the metric `StaticConformal` computes. `one_system` (THEOREM): slice areas
are link counts, records share clocks at `N x/N y`, and Einstein's equation ⇔ (i) the Hamiltonian
constraint `R[h] = 2αρ + 2Λ`, a statement about the links given `ρ`; (ii) the lapse equation
`2 Δ_h N = N (α(ρ + tr S) − 2Λ)`, a statement about the count ratio given `ρ` and the stresses;
(iii) no momentum; (iv) the trace-free space–space equation. `V_of_links`,
`energy_density_of_links`: `α ρ = ½ R[h] − Λ` with `R[h]` computed from the link counts.
`scalarH_sign`: with `Λ = 0`, `ρ ≥ 0` forces `R[h] ≥ 0`, zero exactly where `ρ = 0`.

**§2 The horizon.** `horizon_count_stops`: records at rest at isotropic radius `r > m/2` with
`N = (2r − m)/(2r + m)` share a clock with any record outside at ratio `N(r)/N(r_y)`, which tends
to `0` as `r → m/2`: the outside count stops (premise 6).

**§3 Static matter.** `StressSupport` (NAMED HYPOTHESIS: `∇P = −(ρ + P) ∇ln N`),
`stressSupport_iff`: it is exactly conservation of the fluid at rest. `dust_support_iff`: with no
stress, it forces `ρ ∇N = 0`. `uniform_dust_needs_lambda`: with `N = 1` and dust,
`α (n − 2) ρ = 2Λ`.

**§4–§5 D¹⁷'s test.** `null_ricci_of_einstein`, `fluid_null`, `null_test_links`: where Einstein's
equation holds, `R(k, k) = N² (½R[h] − Λ + αP)(k⁰)²` on the cone, D¹⁷'s pointwise test with
density `N²(ρ + P)`. `esu_null_test`: in the Einstein static universe the test holds at every point
with `ρ₀ > 0`, and the dust is conserved.
-/

namespace Unification.RegistrationCore.LinkCurvature

open Matrix MeasureTheory
open Unification.Geometry
open Unification.RegistrationCore.LapseRate
open Unification.RegistrationCore.LinkCrofton
open Unification.Geometry.StaticConformal
open Unification.Geometry.ConformalFRW (δ δ_self δ_ne ev_C)
open scoped Topology

noncomputable section

/-! ## §1 Links and counts: one system -/

section Links

variable {P : Type*} [Preorder P] {U V : Scalar (3 + 1)}

/-- **NAMED HYPOTHESIS** (conformally flat exchange with counted clocks). At every place `x`: an
isotropic distribution of exchange links whose count through a unit coordinate area is
`e^{2V(x)}` (section W), and records at rest whose counts run in the ratio `N = e^U` to a reference
count (`StaticRates`, premises 1 and 6). -/
structure ConformalLinks (P : Type*) [Preorder P] (U V : Scalar (3 + 1)) where
  μ : Vec (3 + 1) → Measure (Fin 3 → ℝ)
  iso : ∀ x, Isotropic (μ x)
  count : ∀ x, linkCount (μ x) e₀ = Real.exp (2 * ev x V)
  A : Vec (3 + 1) → TickCount P
  R : TickCount P
  rates : StaticRates A R fun x => ev x (StaticEinstein.lapse U)

namespace ConformalLinks

variable (L : ConformalLinks P U V)

/-- The link-counted slice metric `h = e^{2V} δ` and the count ratio, as AB's `LinkLapse`. -/
def toLinkLapse : LinkLapse (Vec (3 + 1)) P where
  μ := L.μ
  h x := Real.exp (2 * ev x V) • 1
  h_pd x := PosDef.one.smul (Real.exp_pos _)
  links x u v := by
    rw [linkCount_isotropic (L.iso x) (u ⨯₃ v), L.count, mul_pow, Real.sq_sqrt (dot_self_nonneg _),
      cross_self_dot]
    simp only [AreaMetric.gram, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  A := L.A
  R := L.R
  N x := ev x (StaticEinstein.lapse U)
  rates := L.rates

/-- **THEOREM** (the assembled metric is the computed one). AB's assembly of the link-counted `h`
and the count ratio `N` is, at every place, the metric `−e^{2U} (dx⁰)² + e^{2V} |dx|²` whose
Einstein tensor `StaticConformal` computes. -/
theorem metric_eq (x : Vec (3 + 1)) :
    L.toLinkLapse.metric x = atPoint x (confStatic U V).g := by
  ext a b
  simp only [LinkLapse.metric, toLinkLapse, atPoint, ev_g]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
  · simp [lapse_sq, ConformalFRW.η_apply, ConformalFRW.eta_of_zero]
  · simp [ConformalFRW.η_apply, δ_ne (Fin.succ_ne_zero b).symm]
  · simp [ConformalFRW.η_apply, δ_ne (Fin.succ_ne_zero a)]
  · simp only [assemble_ss, Matrix.smul_apply, Matrix.one_apply, Fin.cons_succ,
      ConformalFRW.η_apply, ConformalFRW.eta_of_ne (Fin.succ_ne_zero _), StaticEinstein.δ_succ,
      smul_eq_mul, δ, mul_one, Fin.succ_inj]

/-- **THEOREM** (energy density is link curvature; clock rates follow `ρ + tr S`). With `h` from
the links and `N` from the counts, at every place: the assembled metric is the computed one; its
slice areas are the link counts; records at rest at `x` and `y` share a clock at ratio
`N x / N y`; and Einstein's equation with matter `T` holds at `x` exactly when
(i) `R[h] = 2α ρ + 2Λ` (`h` from the links alone, given `ρ`),
(ii) `2 Δ_h N = N (α (ρ + tr S) − 2Λ)` (the count ratio, given `ρ` and the stresses),
(iii) `α T₀ᵢ = α Tᵢ₀ = 0`, and (iv) the trace-free space–space equation. -/
theorem one_system (hU : D 0 U = 0) (hV : D 0 V = 0) (T : Tensor (3 + 1)) (Λ α : ℝ)
    (x : Vec (3 + 1)) :
    L.toLinkLapse.metric x = atPoint x (confStatic U V).g ∧
      (∀ u w, AreaMetricLorentz.gram (L.toLinkLapse.metric x) (Fin.cons 0 u) (Fin.cons 0 w) =
        linkCount (L.μ x) (u ⨯₃ w) ^ 2) ∧
      (∀ y, (L.A y).Shares (L.A x) (ev x (StaticEinstein.lapse U) / ev y (StaticEinstein.lapse U))
        (ev x (StaticEinstein.lapse U) / ev y (StaticEinstein.lapse U))) ∧
      (Einstein U V T Λ α x ↔
        scalarH V x = 2 * α * rho U T x + 2 * Λ ∧ LapseEqH U V T Λ α x ∧
          (∀ j : Fin 3, α * ev x (T 0 j.succ) = 0) ∧ (∀ i : Fin 3, α * ev x (T i.succ 0) = 0) ∧
          TraceFree U V T Λ α x) := by
  obtain ⟨-, hA, -, hR⟩ := L.toLinkLapse.assembled x
  exact ⟨L.metric_eq x, hA, hR, einstein_iff_split hU hV (by norm_num) T Λ α x⟩

/-- The exponent `V` is read off the link counts: `V = ½ log N_μ(e₀)`. -/
theorem V_of_links (x : Vec (3 + 1)) : ev x V = Real.log (linkCount (L.μ x) e₀) / 2 := by
  rw [L.count, Real.log_exp]; ring

/-- **THEOREM** (energy density from the link geometry). If Einstein's equation holds at `x`, the
energy density the record at rest reads is `α ρ = ½ R[h] − Λ`, with `R[h]` the scalar curvature of
the link-counted metric (`scalarH_eq`: the library's scalar curvature of `−(dx⁰)² + h`) and `V`
fixed by the link counts (`V_of_links`). -/
theorem energy_density_of_links (hU : D 0 U = 0) (hV : D 0 V = 0) {T : Tensor (3 + 1)} {Λ α : ℝ}
    {x : Vec (3 + 1)} (h : Einstein U V T Λ α x) :
    α * rho U T x = 1 / 2 * ev x (scalarCurvature (confStatic 0 V)) - Λ := by
  have := ((einstein_iff hU hV T Λ α x).1 h).1
  rw [← scalarH_eq hV, this]; ring

end ConformalLinks

/-- **THEOREM** (energy curves the links). If Einstein's equation holds at `x` with `Λ = 0`,
`α > 0` and `ρ ≥ 0`, then `R[h] ≥ 0`, with `R[h] = 0` exactly where `ρ = 0`. -/
theorem scalarH_sign (hU : D 0 U = 0) (hV : D 0 V = 0) {T : Tensor (3 + 1)} {α : ℝ}
    {x : Vec (3 + 1)} (h : Einstein U V T 0 α x) (hα : 0 < α) (hρ : 0 ≤ rho U T x) :
    0 ≤ scalarH V x ∧ (scalarH V x = 0 ↔ rho U T x = 0) := by
  have hH := ((einstein_iff hU hV T 0 α x).1 h).1
  rw [hH]
  refine ⟨by positivity, ⟨fun h0 => ?_, fun h0 => by rw [h0]; ring⟩⟩
  have : α * rho U T x = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hα.ne'

end Links

/-! ## §2 The horizon of isotropic Schwarzschild: the outside count stops -/

section Horizon

open Unification.Geometry.StaticSchwarzschild

variable {X P : Type*} [Preorder P]

/-- **THEOREM** (the outside count stops at the horizon). Records at rest at places of isotropic
radius `rad x > m/2`, counting in the ratio `N = isoLapse m (rad x)` to a reference
(`StaticRates`), share a clock at ratio `N x / N y` (AB's `redshift`), and that ratio tends to `0`
as `rad x → m/2`: measured against any record outside, the count of a record approaching the
horizon stops. -/
theorem horizon_count_stops {m : ℝ} (hm : 0 < m) {A : X → TickCount P} {R : TickCount P}
    {rad : X → ℝ} (h : StaticRates A R fun x => isoLapse m (rad x)) (y : X) :
    (∀ x, (A y).Shares (A x) (isoLapse m (rad x) / isoLapse m (rad y))
      (isoLapse m (rad x) / isoLapse m (rad y))) ∧
      Filter.Tendsto (fun r => isoLapse m r / isoLapse m (rad y)) (𝓝[>] (m / 2)) (𝓝 0) := by
  refine ⟨fun x => redshift h x y, ?_⟩
  have := (isoLapse_horizon hm).2.2.div_const (isoLapse m (rad y))
  simpa using this

end Horizon

/-! ## §3 Static matter -/

section Matter

variable {n : ℕ} {U V : Scalar (n + 1)}

/-- **NAMED HYPOTHESIS** (stress support). Matter at rest with energy density `ρ` and isotropic
stress `P` (both as the record at rest reads them) whose stress gradient balances the lapse
gradient at every point: `∂_j P = −(ρ + P) ∂_j ln N`. -/
def StressSupport (U ρ P : Scalar (n + 1)) : Prop :=
  ∀ p (j : Fin n), j1 P p j.succ = -(ev p ρ + ev p P) * j1 U p j.succ

/-- **THEOREM** (stress support is conservation). For the fluid at rest in `confStatic U V`,
`∇^a T_{ab} = 0` at every point exactly when `StressSupport U ρ P`, whatever the links `V`. -/
theorem stressSupport_iff (hU : D 0 U = 0) (hV : D 0 V = 0) (ρ P : Scalar (n + 1)) (hρ : D 0 ρ = 0)
    (hP : D 0 P = 0) :
    (∀ p b, ev p (divTensor (confStatic U V) (fluid U V ρ P) b) = 0) ↔ StressSupport U ρ P := by
  constructor
  · intro h p j; exact (tov_iff hU hV ρ P hρ hP p j).1 (h p j.succ)
  · intro h p b
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · exact div_fluid_zero hU hV ρ P hρ hP p
    · exact (tov_iff hU hV ρ P hρ hP p j).2 (h p j)

/-- **THEOREM** (patterns at rest without stress need a uniform clock rate). With `P = 0`,
`StressSupport` holds exactly when `ρ ∇U = 0` at every point: where there is matter, the count
ratio cannot vary. -/
theorem dust_support_iff (ρ : Scalar (n + 1)) :
    StressSupport U ρ 0 ↔ ∀ p (j : Fin n), ev p ρ * j1 U p j.succ = 0 := by
  unfold StressSupport
  simp only [j1, map_zero, add_zero]
  constructor
  · intro h p j; have := h p j; linarith
  · intro h p j; have := h p j; linarith

/-- **THEOREM** (static dust at a uniform clock rate needs `Λ`). With `N = 1` (`U = 0`) and dust,
the lapse equation reads `α (n − 2) ρ = 2Λ`: with `Λ = 0` and `n ≥ 3`, `α ρ = 0`. -/
theorem uniform_dust_needs_lambda (hV : D 0 V = 0) (ρ : Scalar (n + 1)) {Λ α : ℝ} {p : Vec (n + 1)}
    (h : Einstein 0 V (fluid 0 V ρ 0) Λ α p) : α * ((n : ℝ) - 2) * ev p ρ = 2 * Λ := by
  have hL := lapse_equation (map_zero _) hV h
  have h0 : lapH (0 : Scalar (n + 1)) V p = 0 := by
    have hl : StaticEinstein.lapse (0 : Scalar (n + 1)) = C 1 := by
      apply Subtype.ext; funext x
      change Real.exp (1 * (0 : ℝ)) = 1
      simp
    simp [lapH, hl]
  rw [h0, rho_fluid, trS_fluid, StaticEinstein.ev_lapse] at hL
  simp at hL
  linarith

end Matter

/-! ## §4 D¹⁷'s pointwise test, with energy density in the link curvature -/

section NullTest

variable {n : ℕ} {U V : Scalar (n + 1)}

/-- **THEOREM** (Einstein gives the null test). If Einstein's equation holds at `p`, then on every
null `k`: `R(k, k) = α T(k, k)`. -/
theorem null_ricci_of_einstein {T : Tensor (n + 1)} {Λ α : ℝ} {p : Vec (n + 1)}
    (h : Einstein U V T Λ α p) (k : Vec (n + 1)) (hk : metricForm (confStatic U V) p k k = 0) :
    k ⬝ᵥ (atPoint p (ricci (confStatic U V)) *ᵥ k) = α * (k ⬝ᵥ (atPoint p T *ᵥ k)) := by
  unfold metricForm at hk
  have e := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => k ⬝ᵥ (M *ᵥ k)) h
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hk, mul_zero, sub_zero, add_zero] at e
  exact e

/-- **THEOREM** (the fluid on the cone). For the fluid at rest and null `k`:
`T(k, k) = N² (ρ + P) (k⁰)²`. -/
theorem fluid_null (ρ P : Scalar (n + 1)) {p : Vec (n + 1)} (k : Vec (n + 1))
    (hk : metricForm (confStatic U V) p k k = 0) :
    k ⬝ᵥ (atPoint p (fluid U V ρ P) *ᵥ k) =
      ev p (StaticEinstein.lapse U) ^ 2 * (ev p ρ + ev p P) * (k 0 * k 0) := by
  unfold metricForm at hk
  simp only [dotProduct, mulVec, atPoint, ev_g, fluid, map_add, map_mul, ev_C,
    ConformallyFlat.ev_eφ, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ,
    ConformalFRW.η_apply, δ_self, δ_ne (Fin.succ_ne_zero _), δ_ne (Fin.succ_ne_zero _).symm,
    StaticEinstein.δ_succ, ConformalFRW.eta_of_zero, ConformalFRW.eta_of_ne (Fin.succ_ne_zero _),
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, mul_one, one_mul] at hk ⊢
  have hcol : ∀ i : Fin n, ∑ j : Fin n, (δ i j * Real.exp (2 * ev p V) * ev p P) * k j.succ =
      Real.exp (2 * ev p V) * ev p P * k i.succ := fun i => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [δ_ne (Ne.symm hj)]) (by simp)]
    simp
  have hcol' : ∀ i : Fin n, ∑ j : Fin n, Real.exp (2 * ev p V) * δ i j * k j.succ =
      Real.exp (2 * ev p V) * k i.succ := fun i => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [δ_ne (Ne.symm hj)]) (by simp)]
    simp
  simp only [hcol, hcol', Finset.sum_const_zero, add_zero] at hk ⊢
  have hS : ∑ x : Fin n, k x.succ * (Real.exp (2 * ev p V) * ev p P * k x.succ) =
      ev p P * ∑ x : Fin n, k x.succ * (Real.exp (2 * ev p V) * k x.succ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hS, lapse_sq]
  linear_combination (ev p P) * hk

/-- **THEOREM** (D¹⁷'s test, with the density read off the links). If Einstein's equation holds at
`p` with the fluid at rest, then on every null `k`
`R(k, k) = N² (½ R[h] − Λ + α P) (k⁰)²`: the pointwise area-is-count test (`NullDust`, `κ = α`)
holds with coordinate density `N² (ρ + P)`, and `α ρ = ½ R[h] − Λ` is the link curvature. -/
theorem null_test_links (hU : D 0 U = 0) (hV : D 0 V = 0) (ρ P : Scalar (n + 1)) {Λ α : ℝ}
    {p : Vec (n + 1)} (h : Einstein U V (fluid U V ρ P) Λ α p) (k : Vec (n + 1))
    (hk : metricForm (confStatic U V) p k k = 0) :
    k ⬝ᵥ (atPoint p (ricci (confStatic U V)) *ᵥ k) =
      ev p (StaticEinstein.lapse U) ^ 2 * (1 / 2 * scalarH V p - Λ + α * ev p P) * (k 0 * k 0) := by
  rw [null_ricci_of_einstein h k hk, fluid_null ρ P k hk]
  have hH := ((einstein_iff hU hV _ Λ α p).1 h).1
  rw [rho_fluid] at hH
  rw [hH]; ring

end NullTest

/-! ## §5 The Einstein static universe passes D¹⁷'s test with matter everywhere -/

section ESU

open Unification.Geometry.StaticWitness

variable {n : ℕ}

/-- **THEOREM** (area is count with matter, at every point). In the Einstein static universe
(`N = 1`, `h` the round `n`-sphere of radius `a`, dust `α ρ₀ = (n − 1)/a²`,
`Λ = (n − 1)(n − 2)/(2a²)`), at every point and on every null `k`, `R(k, k) = α ρ₀ (k⁰)²`: D¹⁷'s
pointwise test holds with `κ = α` and density `ρ₀ > 0` (`n ≥ 2`, `α > 0`). The dust is conserved
(`N` is uniform). -/
theorem esu_null_test {a α ρ₀ : ℝ} (ha : a ≠ 0) (hρ : α * ρ₀ = ((n : ℝ) - 1) / a ^ 2)
    (p : Vec (n + 1)) (k : Vec (n + 1)) (hk : metricForm (confStatic 0 (esuV a)) p k k = 0) :
    k ⬝ᵥ (atPoint p (ricci (confStatic 0 (esuV a))) *ᵥ k) = α * ρ₀ * (k 0 * k 0) ∧
      ∀ b, ev p (divTensor (confStatic 0 (esuV a)) (fluid 0 (esuV a) (C ρ₀) 0) b) = 0 := by
  have hE := esu_einstein ha hρ p
  refine ⟨?_, fun b => ?_⟩
  · rw [null_ricci_of_einstein hE k hk, fluid_null _ _ k hk]
    have : ev p (StaticEinstein.lapse (0 : Scalar (n + 1))) = 1 := by
      rw [StaticEinstein.ev_lapse]; simp
    rw [this]; simp; ring
  · have hU : D 0 (0 : Scalar (n + 1)) = 0 := map_zero _
    have hc : D 0 (C ρ₀ : Scalar (n + 1)) = 0 := D_const _ _
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · exact div_fluid_zero hU (D0_esuV a) _ _ hc (map_zero _) p
    · rw [div_fluid hU (D0_esuV a) _ _ hc (map_zero _) p j]
      simp [j1]

end ESU

end

end Unification.RegistrationCore.LinkCurvature

#print axioms Unification.RegistrationCore.LinkCurvature.ConformalLinks
#print axioms Unification.RegistrationCore.LinkCurvature.ConformalLinks.toLinkLapse
#print axioms Unification.RegistrationCore.LinkCurvature.ConformalLinks.metric_eq
#print axioms Unification.RegistrationCore.LinkCurvature.ConformalLinks.one_system
#print axioms Unification.RegistrationCore.LinkCurvature.ConformalLinks.V_of_links
#print axioms Unification.RegistrationCore.LinkCurvature.ConformalLinks.energy_density_of_links
#print axioms Unification.RegistrationCore.LinkCurvature.scalarH_sign
#print axioms Unification.RegistrationCore.LinkCurvature.horizon_count_stops
#print axioms Unification.RegistrationCore.LinkCurvature.StressSupport
#print axioms Unification.RegistrationCore.LinkCurvature.stressSupport_iff
#print axioms Unification.RegistrationCore.LinkCurvature.dust_support_iff
#print axioms Unification.RegistrationCore.LinkCurvature.uniform_dust_needs_lambda
#print axioms Unification.RegistrationCore.LinkCurvature.null_ricci_of_einstein
#print axioms Unification.RegistrationCore.LinkCurvature.fluid_null
#print axioms Unification.RegistrationCore.LinkCurvature.null_test_links
#print axioms Unification.RegistrationCore.LinkCurvature.esu_null_test

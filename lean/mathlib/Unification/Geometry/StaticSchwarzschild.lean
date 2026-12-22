import Unification.Geometry.StaticWitness

/-!
# Isotropic Schwarzschild as a solution of the static system on conformally flat links

Section AF of `docs/archive/REGISTRATION_HEAT_LOG.md`, step 3(i). Known physics, formalised.

**Tools (THEOREMS).**
* `comp1`, `D_comp1`, `D_comp1'`, `DD_comp1`: a function smooth on `(c, ∞)` of a scalar field
  `> c` is a scalar field; first- and second-order chain rules for `Geometry.D`.
* `hfun_ge`, `radF`, `rsm`: the smoothed spatial radius `r̃`, smooth on all of `ℝ^{n+1}`, `r̃ > m/2`
  everywhere, `r̃ = |x|` where `|x|² ≥ m²/4 + ε/2` (`rsm_germ`, `rsm_at`), with
  `r̃ ∂_i r̃ = x_i`, `∂_j r̃ ∂_i r̃ + r̃ ∂_j∂_i r̃ = δ_{ij}`, `|∇r̃|² = 1` there (`rsm_first`,
  `rsm_second`, `rsm_unit`).
* `ricciJ_radial`: for radial jets the Ricci tensor vanishes as soon as three numbers do.

**The witness.** `gU m r = log((2r − m)/(2r + m))`, `gV m r = 2 log((2r + m)/(2r))`
(`deriv_gU`, `deriv2_gU`, `deriv_gV`, `deriv2_gV`), `schU = gU ∘ r̃`, `schV = gV ∘ r̃`:
`N = (1 − m/2r)/(1 + m/2r)`, `h = (1 + m/2r)⁴ δ` (`schwarzschild_values`).
* `schwarzschild_ricci`, `schwarzschild_vacuum`: at every point with `|p|² > m²/4 + ε/2` (so, for
  `ε` small, every point with `|p| > m/2`) the Ricci tensor vanishes and the static system holds
  with `T = 0`, `Λ = 0`.
* `isoLapse_horizon`: `N > 0` for `r > m/2`, `N(m/2) = 0`, `N → 0` as `r → m/2⁺`.
* `areal_radius`: the sphere `|x| = r` has `h`-areal radius `(2r + m)²/(4r) ≥ 2m`, equality exactly
  at `r = m/2`: the horizon is the least sphere, of area `16π m²`.
-/

namespace Unification.Geometry.StaticSchwarzschild

open Matrix
open ConformalFRW (δ δ_self δ_ne ev_C)
open ConformalCongruence (coord ev_coord D_coord spw spw_zero sqDist ev_sqDist D_sqDist sqDist_nonneg
  hfun hfun_eq hfun_contDiff germ_D)
open StaticConformal
open scoped ContDiff Topology

noncomputable section

variable {n : ℕ}

/-! ## A smooth function of a scalar field: the chain rule -/

/-- `g ∘ R` for `g` smooth on `(c, ∞)` and `R > c` everywhere. -/
def comp1 (g : ℝ → ℝ) (c : ℝ) (hg : ContDiffOn ℝ ∞ g (Set.Ioi c)) (R : Scalar (n + 1))
    (hR : ∀ x, c < ev x R) : Scalar (n + 1) :=
  ⟨g ∘ R.val, hg.comp_contDiff (show ContDiff ℝ ∞ R.val from R.property) fun x => hR x⟩

theorem ev_comp1 (g : ℝ → ℝ) (c : ℝ) (hg : ContDiffOn ℝ ∞ g (Set.Ioi c)) (R : Scalar (n + 1))
    (hR : ∀ x, c < ev x R) (x : Vec (n + 1)) : ev x (comp1 g c hg R hR) = g (ev x R) := rfl

theorem deriv_contDiffOn {g : ℝ → ℝ} {c : ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioi c)) :
    ContDiffOn ℝ ∞ (deriv g) (Set.Ioi c) :=
  hg.deriv_of_isOpen isOpen_Ioi (by simp)

/-- **THEOREM** (chain rule). `∂_i (g ∘ R) = (g' ∘ R) ∂_i R`. -/
theorem D_comp1 (g : ℝ → ℝ) (c : ℝ) (hg : ContDiffOn ℝ ∞ g (Set.Ioi c)) (R : Scalar (n + 1))
    (hR : ∀ x, c < ev x R) (i : Fin (n + 1)) :
    D i (comp1 g c hg R hR) = comp1 (deriv g) c (deriv_contDiffOn hg) R hR * D i R := by
  apply Subtype.ext; funext x
  change fderiv ℝ (g ∘ R.val) x (Pi.single i 1) = deriv g (R.val x) * fderiv ℝ R.val x (Pi.single i 1)
  have hgx : DifferentiableAt ℝ g (R.val x) :=
    (hg.contDiffAt (Ioi_mem_nhds (hR x))).differentiableAt (by simp)
  have hRx : DifferentiableAt ℝ R.val x :=
    (show ContDiff ℝ ∞ R.val from R.property).differentiable (by simp) x
  rw [(hgx.hasDerivAt.comp_hasFDerivAt x hRx.hasFDerivAt).fderiv]
  simp

theorem D_comp1' (g : ℝ → ℝ) (c : ℝ) (hg : ContDiffOn ℝ ∞ g (Set.Ioi c)) (R : Scalar (n + 1))
    (hR : ∀ x, c < ev x R) (p : Vec (n + 1)) (i : Fin (n + 1)) :
    j1 (comp1 g c hg R hR) p i = deriv g (ev p R) * j1 R p i := by
  rw [j1, D_comp1, map_mul, ev_comp1, j1]

/-- **THEOREM** (second-order chain rule). `∂_j∂_i (g ∘ R) = g'' ∂_j R ∂_i R + g' ∂_j∂_i R`. -/
theorem DD_comp1 (g : ℝ → ℝ) (c : ℝ) (hg : ContDiffOn ℝ ∞ g (Set.Ioi c)) (R : Scalar (n + 1))
    (hR : ∀ x, c < ev x R) (p : Vec (n + 1)) (i j : Fin (n + 1)) :
    j2 (comp1 g c hg R hR) p j i =
      deriv (deriv g) (ev p R) * j1 R p j * j1 R p i + deriv g (ev p R) * j2 R p j i := by
  rw [j2, D_comp1, D_mul, D_comp1, map_add, map_mul, map_mul, map_mul, ev_comp1, ev_comp1, j1, j1,
    j2]

/-! ## A smoothed radius -/

theorem hfun_ge (t : ℝ) : 1 / 4 ≤ hfun t := by
  unfold hfun
  have h0 := Real.smoothTransition.nonneg (4 * t - 1)
  have h1 := Real.smoothTransition.le_one (4 * t - 1)
  by_cases ht : t ≤ 1 / 4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · push_neg at ht
    nlinarith

/-- `F(s) = √(b + ε h((s − b)/ε))`: smooth, `> √(b + ε/4)`, and `√s` for `s ≥ b + ε/2`. -/
def radF (b ε : ℝ) (s : ℝ) : ℝ := Real.sqrt (b + ε * hfun ((s - b) / ε))

theorem radF_inner_pos {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) (s : ℝ) :
    b + ε / 4 ≤ b + ε * hfun ((s - b) / ε) := by
  have := hfun_ge ((s - b) / ε); nlinarith

theorem radF_contDiff {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) : ContDiff ℝ ∞ (radF b ε) := by
  unfold radF
  refine ContDiff.sqrt (contDiff_const.add (contDiff_const.mul (hfun_contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const ε)))) fun s => ?_
  have := radF_inner_pos hb hε s
  exact (show (0 : ℝ) < _ by linarith).ne'

theorem radF_eq {b ε s : ℝ} (hε : 0 < ε) (hs : b + ε / 2 ≤ s) : radF b ε s = Real.sqrt s := by
  unfold radF
  rw [hfun_eq (by rw [le_div_iff₀ hε]; linarith)]
  congr 1; field_simp; ring

/-- The smoothed spatial radius `r̃ = F(|x|²)`, `b = m²/4`: smooth on `ℝ^{n+1}`, `r̃ > m/2`
everywhere, and `r̃ = |x|` where `|x|² ≥ m²/4 + ε/2`. -/
def rsm (m ε : ℝ) (hε : 0 < ε) : Scalar (n + 1) :=
  comp1 (radF (m ^ 2 / 4) ε) (-1) (radF_contDiff (by positivity) hε).contDiffOn (sqDist 0)
    fun x => by have := sqDist_nonneg (0 : Vec (n + 1)) x; linarith

theorem ev_rsm (m ε : ℝ) (hε : 0 < ε) (x : Vec (n + 1)) :
    ev x (rsm m ε hε) = radF (m ^ 2 / 4) ε (ev x (sqDist 0)) := rfl

theorem rsm_gt {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (x : Vec (n + 1)) : m / 2 < ev x (rsm m ε hε) := by
  rw [ev_rsm, radF]
  have h := radF_inner_pos (b := m ^ 2 / 4) (by positivity) hε (ev x (sqDist 0))
  rw [show m / 2 = Real.sqrt ((m / 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

theorem rsm_pos {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (x : Vec (n + 1)) : 0 < ev x (rsm m ε hε) :=
  lt_trans (by positivity) (rsm_gt hm hε x)

theorem D0_rsm (m ε : ℝ) (hε : 0 < ε) : D 0 (rsm (n := n) m ε hε) = 0 := by
  rw [rsm, D_comp1, D_sqDist, spw_zero, mul_zero, show (C (0 : ℝ) : Scalar (n + 1)) = 0 from rfl,
    zero_mul, mul_zero]

/-- Near a point with `|p|² > m²/4 + ε/2`, `r̃² = |x|²`. -/
theorem rsm_germ {m ε : ℝ} (hε : 0 < ε) {p : Vec (n + 1)}
    (hp : m ^ 2 / 4 + ε / 2 < ev p (sqDist 0)) :
    (rsm m ε hε * rsm m ε hε - sqDist 0).val =ᶠ[𝓝 p] 0 := by
  have hc : Continuous (sqDist (0 : Vec (n + 1))).val :=
    (show ContDiff ℝ ∞ (sqDist (0 : Vec (n + 1))).val from (sqDist 0).property).continuous
  have hev : ∀ᶠ x in 𝓝 p, m ^ 2 / 4 + ε / 2 < (sqDist (0 : Vec (n + 1))).val x :=
    hc.continuousAt.eventually (lt_mem_nhds hp)
  filter_upwards [hev] with x hx
  change m ^ 2 / 4 + ε / 2 < ev x (sqDist 0) at hx
  change ev x (rsm m ε hε) * ev x (rsm m ε hε) - ev x (sqDist 0) = 0
  rw [ev_rsm, radF_eq hε hx.le, Real.mul_self_sqrt (sqDist_nonneg 0 x)]
  ring

theorem rsm_at {m ε : ℝ} (hε : 0 < ε) {p : Vec (n + 1)}
    (hp : m ^ 2 / 4 + ε / 2 < ev p (sqDist 0)) :
    ev p (rsm m ε hε) = Real.sqrt (ev p (sqDist 0)) := by
  rw [ev_rsm, radF_eq hε hp.le]

/-- **THEOREM**. `r̃ ∂_i r̃ = spw_i x_i` at `p`. -/
theorem rsm_first {m ε : ℝ} (hε : 0 < ε) {p : Vec (n + 1)}
    (hp : m ^ 2 / 4 + ε / 2 < ev p (sqDist 0)) (i : Fin (n + 1)) :
    ev p (rsm m ε hε) * j1 (rsm m ε hε) p i = spw i * p i := by
  have h := partial_zero_of_germ (rsm_germ hε hp) i
  simp only [map_sub, D_mul, D_sqDist, map_add, map_mul, ev_C, ev_coord, Pi.zero_apply,
    sub_zero] at h
  rw [j1]; linarith

/-- **THEOREM**. `∂_j r̃ ∂_i r̃ + r̃ ∂_j∂_i r̃ = spw_i δ_{ij}` at `p`. -/
theorem rsm_second {m ε : ℝ} (hε : 0 < ε) {p : Vec (n + 1)}
    (hp : m ^ 2 / 4 + ε / 2 < ev p (sqDist 0)) (i j : Fin (n + 1)) :
    j1 (rsm m ε hε) p j * j1 (rsm m ε hε) p i + ev p (rsm m ε hε) * j2 (rsm m ε hε) p j i =
      spw i * δ i j := by
  have h := partial_zero_of_germ (germ_D (rsm_germ hε hp) i) j
  simp only [map_sub, D_mul, D_sqDist, D_coord, D_const, map_add, map_mul, ev_C, sub_zero,
    zero_mul, map_zero] at h
  rw [j1, j1, j2]; linear_combination h / 2

/-! ## The isotropic profiles -/

/-- `log N` for isotropic Schwarzschild: `N = (2r − m)/(2r + m) = (1 − m/2r)/(1 + m/2r)`. -/
def gU (m : ℝ) (s : ℝ) : ℝ := Real.log (2 * s - m) - Real.log (2 * s + m)

/-- `V` for isotropic Schwarzschild: `e^V = ((2r + m)/(2r))² = (1 + m/2r)²`, so `h = (1 + m/2r)⁴ δ`. -/
def gV (m : ℝ) (s : ℝ) : ℝ := 2 * (Real.log (2 * s + m) - Real.log (2 * s))

variable {m : ℝ}

theorem lin_pos (hm : 0 < m) {s : ℝ} (hs : s ∈ Set.Ioi (m / 2)) :
    0 < 2 * s - m ∧ 0 < 2 * s + m ∧ 0 < 2 * s := by
  simp only [Set.mem_Ioi] at hs
  refine ⟨by linarith, by linarith, by linarith⟩

theorem gU_contDiffOn (hm : 0 < m) : ContDiffOn ℝ ∞ (gU m) (Set.Ioi (m / 2)) := by
  unfold gU
  have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => 2 * s - m) (Set.Ioi (m / 2)) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const |>.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun s : ℝ => 2 * s + m) (Set.Ioi (m / 2)) :=
    (contDiff_const.mul contDiff_id).add contDiff_const |>.contDiffOn
  exact (h1.log fun s hs => (lin_pos hm hs).1.ne').sub (h2.log fun s hs => (lin_pos hm hs).2.1.ne')

theorem gV_contDiffOn (hm : 0 < m) : ContDiffOn ℝ ∞ (gV m) (Set.Ioi (m / 2)) := by
  unfold gV
  have h2 : ContDiffOn ℝ ∞ (fun s : ℝ => 2 * s + m) (Set.Ioi (m / 2)) :=
    (contDiff_const.mul contDiff_id).add contDiff_const |>.contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun s : ℝ => 2 * s) (Set.Ioi (m / 2)) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  exact contDiffOn_const.mul ((h2.log fun s hs => (lin_pos hm hs).2.1.ne').sub
    (h3.log fun s hs => (lin_pos hm hs).2.2.ne'))

theorem hasDerivAt_lin (a c s : ℝ) : HasDerivAt (fun t : ℝ => a * t + c) a s := by
  simpa using ((hasDerivAt_id s).const_mul a).add_const c

theorem deriv_gU (hm : 0 < m) {s : ℝ} (hs : m / 2 < s) :
    deriv (gU m) s = 2 / (2 * s - m) - 2 / (2 * s + m) := by
  obtain ⟨h1, h2, -⟩ := lin_pos hm (Set.mem_Ioi.2 hs)
  have d1 : HasDerivAt (fun t : ℝ => Real.log (2 * t - m)) (2 / (2 * s - m)) s := by
    have := (hasDerivAt_lin 2 (-m) s).log (by linarith)
    simpa [sub_eq_add_neg] using this
  have d2 : HasDerivAt (fun t : ℝ => Real.log (2 * t + m)) (2 / (2 * s + m)) s :=
    (hasDerivAt_lin 2 m s).log h2.ne'
  exact (d1.sub d2).deriv

theorem hasDerivAt_recip (k a c s : ℝ) (h : a * s + c ≠ 0) :
    HasDerivAt (fun t : ℝ => k / (a * t + c)) (-(k * a) / (a * s + c) ^ 2) s := by
  have := (hasDerivAt_const s k).div (hasDerivAt_lin a c s) h
  exact this.congr_deriv (by ring)

theorem deriv_gV (hm : 0 < m) {s : ℝ} (hs : m / 2 < s) :
    deriv (gV m) s = 2 * (2 / (2 * s + m) - 2 / (2 * s + 0)) := by
  obtain ⟨-, h2, h3⟩ := lin_pos hm (Set.mem_Ioi.2 hs)
  have d2 : HasDerivAt (fun t : ℝ => Real.log (2 * t + m)) (2 / (2 * s + m)) s :=
    (hasDerivAt_lin 2 m s).log h2.ne'
  have d3 : HasDerivAt (fun t : ℝ => Real.log (2 * t)) (2 / (2 * s + 0)) s := by
    have := (hasDerivAt_lin 2 0 s).log (by linarith)
    simpa using this
  exact ((d2.sub d3).const_mul 2).deriv

theorem deriv2_gU (hm : 0 < m) {s : ℝ} (hs : m / 2 < s) :
    deriv (deriv (gU m)) s = -4 / (2 * s - m) ^ 2 + 4 / (2 * s + m) ^ 2 := by
  have he : deriv (gU m) =ᶠ[𝓝 s] fun t => 2 / (2 * t + -m) - 2 / (2 * t + m) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [deriv_gU hm ht, sub_eq_add_neg (2 * t) m]
  rw [he.deriv_eq]
  obtain ⟨h1, h2, -⟩ := lin_pos hm (Set.mem_Ioi.2 hs)
  have d := (hasDerivAt_recip 2 2 (-m) s (by linarith)).sub (hasDerivAt_recip 2 2 m s h2.ne')
  exact d.deriv.trans (by rw [← sub_eq_add_neg]; ring)

theorem deriv2_gV (hm : 0 < m) {s : ℝ} (hs : m / 2 < s) :
    deriv (deriv (gV m)) s = 2 * (-4 / (2 * s + m) ^ 2 + 4 / (2 * s + 0) ^ 2) := by
  have he : deriv (gV m) =ᶠ[𝓝 s] fun t => 2 * (2 / (2 * t + m) - 2 / (2 * t + 0)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht using deriv_gV hm ht
  rw [he.deriv_eq]
  obtain ⟨-, h2, h3⟩ := lin_pos hm (Set.mem_Ioi.2 hs)
  have d := ((hasDerivAt_recip 2 2 m s h2.ne').sub
    (hasDerivAt_recip 2 2 0 s (by linarith))).const_mul 2
  exact d.deriv.trans (by ring)

/-! ## Radial jets -/

theorem sum_spw' : ∑ a : Fin (n + 1), spw a = n := StaticWitness.sum_spw

/-- **THEOREM** (the Ricci tensor for radial jets). If `∂_i U = U₁ ρ_i`,
`∂_j∂_i U = U₂ ρ_j ρ_i + U₁ K_{ji}` (likewise `V`), with `ρ₀ = 0`, `|ρ|² = 1` and
`ρ_j ρ_i + r K_{ji} = spw_i δ_{ij}` (the jets of the radius), then the Ricci tensor vanishes as soon as
three numbers do: `U₂ + (n − 1) U₁/r + U₁² + (n − 2) U₁V₁`,
`−U₂ + U₁/r − U₁² + 2U₁V₁ − (n − 2)(V₂ − V₁/r − V₁²)` and
`−U₁/r − (n − 2)V₁/r − V₂ − (n − 1)V₁/r − (n − 2)V₁² − U₁V₁`. -/
theorem ricciJ_radial (ρ : Fin (n + 1) → ℝ) (K : Fin (n + 1) → Fin (n + 1) → ℝ) {r : ℝ} (hr : r ≠ 0)
    (hρ0 : ρ 0 = 0) (hK : ∀ i j, ρ j * ρ i + r * K j i = spw i * δ i j)
    (hsum : ∑ a, ρ a * ρ a = 1) (U1 U2 V1 V2 E : ℝ)
    (h00 : U2 + ((n : ℝ) - 1) * U1 / r + U1 ^ 2 + ((n : ℝ) - 2) * U1 * V1 = 0)
    (hrr : -U2 + U1 / r - U1 ^ 2 + 2 * U1 * V1 - ((n : ℝ) - 2) * (V2 - V1 / r - V1 ^ 2) = 0)
    (hd : -U1 / r - ((n : ℝ) - 2) * V1 / r - V2 - ((n : ℝ) - 1) * V1 / r - ((n : ℝ) - 2) * V1 ^ 2 -
      U1 * V1 = 0)
    (b t : Fin (n + 1)) :
    ricciJ (fun a => U1 * ρ a) (fun a => V1 * ρ a) (fun j i => U2 * ρ j * ρ i + U1 * K j i)
      (fun j i => V2 * ρ j * ρ i + V1 * K j i) E b t = 0 := by
  have hKe : ∀ i j, K j i = (spw i * δ i j - ρ j * ρ i) / r := fun i j => by
    rw [eq_div_iff hr]; linarith [hK i j]
  have hKs : ∑ a, K a a = ((n : ℝ) - 1) / r := by
    simp only [hKe, δ_self, mul_one, ← Finset.sum_div, Finset.sum_sub_distrib, sum_spw', hsum]
  have s1 : ∑ a, (U2 * ρ a * ρ a + U1 * K a a) = U2 + U1 * (((n : ℝ) - 1) / r) := by
    simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hsum, hKs]; ring
  have s2 : ∑ a, (V2 * ρ a * ρ a + V1 * K a a) = V2 + V1 * (((n : ℝ) - 1) / r) := by
    simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hsum, hKs]; ring
  have s3 : ∀ A B : ℝ, ∑ a, A * ρ a * (B * ρ a) = A * B := fun A B => by
    rw [show (fun a => A * ρ a * (B * ρ a)) = fun a => (A * B) * (ρ a * ρ a) by funext a; ring,
      ← Finset.mul_sum, hsum, mul_one]
  rw [ricciJ, s1, s2, s3, s3, s3]
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
  · simp only [δ_self, sub_self, mul_zero, add_zero, one_mul, zero_mul]
    rw [show U2 + U1 * (((n : ℝ) - 1) / r) + U1 * U1 + ((n : ℝ) - 2) * (U1 * V1) =
      U2 + ((n : ℝ) - 1) * U1 / r + U1 ^ 2 + ((n : ℝ) - 2) * U1 * V1 by ring, h00, mul_zero]
  · simp [δ_ne (Fin.succ_ne_zero t)]
  · simp [δ_ne (Fin.succ_ne_zero b)]
  · have hs : spw t.succ = 1 := by simp [spw, Fin.succ_ne_zero]
    simp only [δ_ne (Fin.succ_ne_zero _), sub_zero, mul_zero, zero_mul, zero_add, one_mul,
      hKe, hs]
    have hδ : δ t.succ b.succ = δ b.succ t.succ := by
      unfold δ; by_cases h : t.succ = b.succ
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [hδ]
    linear_combination (ρ b.succ * ρ t.succ) * hrr + δ b.succ t.succ * hd
/-! ## Schwarzschild in isotropic form -/

variable {ε : ℝ}

/-- `U = log N` of isotropic Schwarzschild, `N = (2r̃ − m)/(2r̃ + m)`. -/
def schU (hm : 0 < m) (hε : 0 < ε) : Scalar (3 + 1) :=
  comp1 (gU m) (m / 2) (gU_contDiffOn hm) (rsm m ε hε) (rsm_gt hm hε)

/-- `V` of isotropic Schwarzschild, `e^{2V} = (1 + m/2r̃)⁴`. -/
def schV (hm : 0 < m) (hε : 0 < ε) : Scalar (3 + 1) :=
  comp1 (gV m) (m / 2) (gV_contDiffOn hm) (rsm m ε hε) (rsm_gt hm hε)

theorem D0_schU (hm : 0 < m) (hε : 0 < ε) : D 0 (schU hm hε) = 0 := by
  rw [schU, D_comp1, D0_rsm, mul_zero]

theorem D0_schV (hm : 0 < m) (hε : 0 < ε) : D 0 (schV hm hε) = 0 := by
  rw [schV, D_comp1, D0_rsm, mul_zero]

/-- **THEOREM** (the radius's jets have unit gradient). `|∇r̃|² = 1` at `p`. -/
theorem rsm_unit (hm : 0 < m) (hε : 0 < ε) {p : Vec (n + 1)}
    (hp : m ^ 2 / 4 + ε / 2 < ev p (sqDist 0)) :
    ∑ a, j1 (rsm m ε hε) p a * j1 (rsm m ε hε) p a = 1 := by
  have hr := rsm_pos hm hε p
  have hQ : ev p (rsm m ε hε) ^ 2 = ev p (sqDist 0) := by
    rw [rsm_at hε hp, Real.sq_sqrt (sqDist_nonneg 0 p)]
  have : ev p (rsm m ε hε) ^ 2 * ∑ a, j1 (rsm m ε hε) p a * j1 (rsm m ε hε) p a =
      ev p (rsm m ε hε) ^ 2 := by
    rw [Finset.mul_sum]
    conv_rhs => rw [hQ, ev_sqDist]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := rsm_first hε hp a
    have h2 := ConformalCongruence.spw_sq a
    simp only [Pi.zero_apply, sub_zero]
    linear_combination (spw a * p a + ev p (rsm m ε hε) * j1 (rsm m ε hε) p a) * h1 +
      (p a * p a) * h2
  have hr2 : ev p (rsm m ε hε) ^ 2 ≠ 0 := by positivity
  exact mul_left_cancel₀ hr2 (this.trans (mul_one _).symm)

/-- **THEOREM** (isotropic Schwarzschild is a vacuum solution). For `m > 0` and every point with
`|p|² > m²/4 + ε/2` (so every point with `|p| > m/2`, for `ε` small), the Ricci tensor of
`−N² (dx⁰)² + (1 + m/2r)⁴ |dx|²`, `N = (1 − m/2r)/(1 + m/2r)`, vanishes at `p`. Computed from
`Geometry.ricci` (`StaticConformal.ricci_eq`). -/
theorem schwarzschild_ricci (hm : 0 < m) (hε : 0 < ε) {p : Vec (3 + 1)}
    (hp : m ^ 2 / 4 + ε / 2 < ev p (sqDist 0)) (b t : Fin (3 + 1)) :
    ev p (ricci (confStatic (schU hm hε) (schV hm hε)) b t) = 0 := by
  set R := rsm (n := 3) m ε hε
  set r := ev p R
  have hrm : m / 2 < r := rsm_gt hm hε p
  have hr : 0 < r := rsm_pos hm hε p
  have hU1 : j1 (schU hm hε) p = fun a => deriv (gU m) r * j1 R p a :=
    funext fun a => D_comp1' _ _ _ _ _ p a
  have hV1 : j1 (schV hm hε) p = fun a => deriv (gV m) r * j1 R p a :=
    funext fun a => D_comp1' _ _ _ _ _ p a
  have hU2 : j2 (schU hm hε) p = fun j i => deriv (deriv (gU m)) r * j1 R p j * j1 R p i +
      deriv (gU m) r * j2 R p j i := funext fun j => funext fun i => DD_comp1 _ _ _ _ _ p i j
  have hV2 : j2 (schV hm hε) p = fun j i => deriv (deriv (gV m)) r * j1 R p j * j1 R p i +
      deriv (gV m) r * j2 R p j i := funext fun j => funext fun i => DD_comp1 _ _ _ _ _ p i j
  rw [ricci_eq (D0_schU hm hε) (D0_schV hm hε), hU1, hV1, hU2, hV2]
  have hρ0 : j1 R p 0 = 0 := by simp [R, j1, D0_rsm]
  refine ricciJ_radial (j1 R p) (j2 R p) hr.ne' hρ0 (fun i j => rsm_second hε hp i j)
    (rsm_unit hm hε hp) _ _ _ _ _ ?_ ?_ ?_ b t <;>
  · simp only [deriv_gU hm hrm, deriv2_gU hm hrm, deriv_gV hm hrm, deriv2_gV hm hrm]
    have h1 : 2 * r - m ≠ 0 := by linarith
    have h2 : 2 * r + m ≠ 0 := by linarith
    push_cast
    field_simp
    ring

/-- **THEOREM** (vacuum). At every such point the static system holds with `T = 0`, `Λ = 0`:
`ρ = 0`, no stress. -/
theorem schwarzschild_vacuum (hm : 0 < m) (hε : 0 < ε) {p : Vec (3 + 1)}
    (hp : m ^ 2 / 4 + ε / 2 < ev p (sqDist 0)) (α : ℝ) :
    Einstein (schU hm hε) (schV hm hε) 0 0 α p := by
  have hR : ∀ b t, ev p (ricci (confStatic (schU hm hε) (schV hm hε)) b t) = 0 :=
    schwarzschild_ricci hm hε hp
  have hS : ev p (scalarCurvature (confStatic (schU hm hε) (schV hm hε))) = 0 := by
    simp [scalarCurvature, map_sum, map_mul, hR]
  unfold Einstein
  ext a b
  simp [atPoint, hR, hS]

/-- **THEOREM** (the lapse at `p` is the isotropic one). `N(p) = (2r − m)/(2r + m)`, `r = |p|`, and
`e^{V(p)} = ((2r + m)/(2r))²`. -/
theorem schwarzschild_values (hm : 0 < m) (hε : 0 < ε) {p : Vec (3 + 1)}
    (hp : m ^ 2 / 4 + ε / 2 < ev p (sqDist 0)) :
    ev p (StaticEinstein.lapse (schU hm hε)) =
        (2 * Real.sqrt (ev p (sqDist 0)) - m) / (2 * Real.sqrt (ev p (sqDist 0)) + m) ∧
      Real.exp (ev p (schV hm hε)) =
        ((2 * Real.sqrt (ev p (sqDist 0)) + m) / (2 * Real.sqrt (ev p (sqDist 0)))) ^ 2 := by
  have hr := rsm_at (n := 3) hε hp
  have hrm : m / 2 < ev p (rsm (n := 3) m ε hε) := rsm_gt hm hε p
  rw [← hr]
  set r := ev p (rsm (n := 3) m ε hε)
  have h1 : 0 < 2 * r - m := by linarith
  have h2 : 0 < 2 * r + m := by linarith
  have h3 : 0 < 2 * r := by linarith
  constructor
  · rw [StaticEinstein.ev_lapse]
    change Real.exp (gU m r) = _
    rw [gU, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
  · change Real.exp (gV m r) = _
    rw [gV, show 2 * (Real.log (2 * r + m) - Real.log (2 * r)) =
      2 * Real.log ((2 * r + m) / (2 * r)) by rw [Real.log_div h2.ne' h3.ne'],
      StaticConformal.exp_split, Real.exp_log (div_pos h2 h3)]

/-! ## The horizon -/

/-- The isotropic lapse `N(r) = (2r − m)/(2r + m)`. -/
def isoLapse (m r : ℝ) : ℝ := (2 * r - m) / (2 * r + m)

/-- **THEOREM** (the outside count stops at `r = m/2`). `N > 0` for `r > m/2`, `N(m/2) = 0`, and
`N → 0` as `r → m/2` from outside. -/
theorem isoLapse_horizon (hm : 0 < m) :
    (∀ r, m / 2 < r → 0 < isoLapse m r) ∧ isoLapse m (m / 2) = 0 ∧
      Filter.Tendsto (isoLapse m) (𝓝[>] (m / 2)) (𝓝 0) := by
  have h0 : isoLapse m (m / 2) = 0 := by
    unfold isoLapse; rw [show 2 * (m / 2) - m = 0 by ring, zero_div]
  refine ⟨fun r hr => div_pos (by linarith) (by linarith), h0, ?_⟩
  have hc : ContinuousAt (isoLapse m) (m / 2) := by
    unfold isoLapse
    exact ((continuous_const.mul continuous_id).sub continuous_const).continuousAt.div
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
      (show (2 : ℝ) * (m / 2) + m ≠ 0 by
        have : (0 : ℝ) < 2 * (m / 2) + m := by linarith
        exact this.ne')
  rw [← h0]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **THEOREM** (the horizon is the least sphere). The sphere `|x| = r` has area `4π R²` in `h`,
`R = r (1 + m/2r)² = (2r + m)²/(4r)`. `R ≥ 2m` for every `r > 0`, with equality exactly at
`r = m/2`: the horizon is the least sphere, of area `16π m²`. -/
theorem areal_radius (_hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    2 * m ≤ (2 * r + m) ^ 2 / (4 * r) ∧ ((2 * r + m) ^ 2 / (4 * r) = 2 * m ↔ r = m / 2) := by
  have h4 : 0 < 4 * r := by linarith
  constructor
  · rw [le_div_iff₀ h4]; nlinarith [sq_nonneg (2 * r - m)]
  · rw [div_eq_iff h4.ne']
    constructor
    · intro h
      have : (2 * r - m) ^ 2 = 0 := by nlinarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    · intro h; subst h; ring

end

end Unification.Geometry.StaticSchwarzschild

#print axioms Unification.Geometry.StaticSchwarzschild.comp1
#print axioms Unification.Geometry.StaticSchwarzschild.ev_comp1
#print axioms Unification.Geometry.StaticSchwarzschild.deriv_contDiffOn
#print axioms Unification.Geometry.StaticSchwarzschild.D_comp1
#print axioms Unification.Geometry.StaticSchwarzschild.D_comp1'
#print axioms Unification.Geometry.StaticSchwarzschild.DD_comp1
#print axioms Unification.Geometry.StaticSchwarzschild.hfun_ge
#print axioms Unification.Geometry.StaticSchwarzschild.radF
#print axioms Unification.Geometry.StaticSchwarzschild.radF_inner_pos
#print axioms Unification.Geometry.StaticSchwarzschild.radF_contDiff
#print axioms Unification.Geometry.StaticSchwarzschild.radF_eq
#print axioms Unification.Geometry.StaticSchwarzschild.rsm
#print axioms Unification.Geometry.StaticSchwarzschild.ev_rsm
#print axioms Unification.Geometry.StaticSchwarzschild.rsm_gt
#print axioms Unification.Geometry.StaticSchwarzschild.rsm_pos
#print axioms Unification.Geometry.StaticSchwarzschild.D0_rsm
#print axioms Unification.Geometry.StaticSchwarzschild.rsm_germ
#print axioms Unification.Geometry.StaticSchwarzschild.rsm_at
#print axioms Unification.Geometry.StaticSchwarzschild.rsm_first
#print axioms Unification.Geometry.StaticSchwarzschild.rsm_second
#print axioms Unification.Geometry.StaticSchwarzschild.gU
#print axioms Unification.Geometry.StaticSchwarzschild.gV
#print axioms Unification.Geometry.StaticSchwarzschild.lin_pos
#print axioms Unification.Geometry.StaticSchwarzschild.gU_contDiffOn
#print axioms Unification.Geometry.StaticSchwarzschild.gV_contDiffOn
#print axioms Unification.Geometry.StaticSchwarzschild.hasDerivAt_lin
#print axioms Unification.Geometry.StaticSchwarzschild.deriv_gU
#print axioms Unification.Geometry.StaticSchwarzschild.hasDerivAt_recip
#print axioms Unification.Geometry.StaticSchwarzschild.deriv_gV
#print axioms Unification.Geometry.StaticSchwarzschild.deriv2_gU
#print axioms Unification.Geometry.StaticSchwarzschild.deriv2_gV
#print axioms Unification.Geometry.StaticSchwarzschild.sum_spw'
#print axioms Unification.Geometry.StaticSchwarzschild.ricciJ_radial
#print axioms Unification.Geometry.StaticSchwarzschild.schU
#print axioms Unification.Geometry.StaticSchwarzschild.schV
#print axioms Unification.Geometry.StaticSchwarzschild.D0_schU
#print axioms Unification.Geometry.StaticSchwarzschild.D0_schV
#print axioms Unification.Geometry.StaticSchwarzschild.rsm_unit
#print axioms Unification.Geometry.StaticSchwarzschild.schwarzschild_ricci
#print axioms Unification.Geometry.StaticSchwarzschild.schwarzschild_vacuum
#print axioms Unification.Geometry.StaticSchwarzschild.schwarzschild_values
#print axioms Unification.Geometry.StaticSchwarzschild.isoLapse
#print axioms Unification.Geometry.StaticSchwarzschild.isoLapse_horizon
#print axioms Unification.Geometry.StaticSchwarzschild.areal_radius

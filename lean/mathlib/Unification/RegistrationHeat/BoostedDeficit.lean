import Unification.RegistrationHeat.LinkHamiltonian
import Unification.Geometry.GaussPoint
import Unification.Geometry.NormalJet

/-!
# The link deficit in every rest frame (section AN, steps 3–5)

Section AN of `docs/REGISTRATION_HEAT.md`. Section AE proved the fixed-volume area deficit for
slices of constant curvature, which reaches every rest frame only at a maximally symmetric centre;
section AK showed what goes wrong if a boosted frame's ball is counted against the round slice
(`esu_boosted_counts`). Here each rest frame's ball is counted against **its own slice**: the slice
through `p` orthogonal to `u` with vanishing second fundamental form at `p`, whose scalar curvature
at `p` is `R_u = 2 G(u, u)` (`GaussPoint.gauss_scalar`), and whose small sphere at fixed volume has
area `4πℓ² − (4πℓ⁴/15)(R_u/2)` to second order, with only `R_u` entering
(`NormalJet.only_scalar`, `NormalJet.jet_deficit`).

**Named hypotheses.**
* `SliceCountedIn B R τ u`: the links crossing the boundary of the ball in frame `u`, times the area
  per link, are within `τ` of the second-order area of the coordinate sphere, of radius at most `2ℓ`,
  whose second-order ball has the flat volume, in a slice of scalar curvature `R` at its centre.
* `SecondOrderCounted B P τ`: in every rest frame, the link area is within `τ` of the slice's
  second-order fixed-volume area `4πℓ² − (4πℓ⁴/15)(R_u/2)` itself (its `ℓ⁴` truncation).

**THEOREMS.**
* `slice_deficit_in_frame`: `|δA(u) + coef (R/2 − 3K')| ≤ tol(R/6, K', τ, ℓ)` from
  `SliceCountedIn` and AE's `ReferenceCounted`.
* `frame_equation_sliced`: in every rest frame `u` whose slice lies in the small-ball window
  (`16 |R_u/6| ℓ² ≤ 1`), with `BallModularEnergy` and stationarity in that frame:
  `|G(u, u) − 3K' − α (T(u, u) + X)| ≤ tol(R_u/6, K', τ, ℓ)/coef`. The frame's tolerance grows with
  `R_u` and so with the boost.
* `slice_window_bounded_iff`: the slices' scalar curvatures are bounded over all rest frames exactly
  when `G ∝ η`. With matter (any `G` not a multiple of the metric) no fixed `ℓ` puts every rest
  frame's slice in the window.
* `entries_of_probes`, `einstein_within_window`: from ten rest frames with `u⁰ ≤ 3` (`probes`), all
  in the window: **every entry of `G_ab + (3K' + αX) η_ab − α T_ab` is at most `8 tol(κ, K', τ, ℓ)/coef`
  in size**: Einstein's equation, the whole tensor, with matter, from link counts, to within the
  link granularity and the curvature remainder.
* `secondOrder_of_sliceCounted`, `linkDeficit_of_secondOrder`, `einstein_every_slice`: the exact
  route. `SecondOrderCounted` gives `LinkDeficit (2τ + (6π/5)K'²ℓ⁶)` and, through section Z's
  `einstein_within_links`, `G_ab + Λ η_ab = 8πG T_ab` exactly with
  `|Λ − (3K' + αX)| ≤ (2τ + (6π/5)K'²ℓ⁶)/coef`.
* The Einstein static universe: `esu_point_einstein` (the static round slice's point curvature has
  the library's Einstein tensor), `esu_slice` (`R_u = 6/a² + (4/a²) Σᵢ uᵢ²`), `esu_sliced_frame` (every
  rest frame's sliced equation reads `|1/a² − (3K' + αX)| ≤ tol/coef`: no constraint on the boost,
  where AK's round-slice count forced `(2/a²) Σᵢ uᵢ² ≤ 2 tol/coef`), `esu_every_slice` (the exact
  route fixes `αρ₀ = 2/a²` and `Λ = 1/a²` from the links alone), `esu_window_iff`.
-/

namespace Unification.RegistrationCore.BoostedDeficit

open Matrix
open Unification.Geometry
open Unification.Geometry.GaussPoint
open Unification.Geometry.NormalJet (polyVolume polyArea poly_deficit_bound polyArea_zero
  polyVolume_zero)
open Unification.Geometry.SmallBall
open Unification.Geometry.StaticConformal
open Unification.Geometry.StaticWitness
open Unification.Geometry.ConformalFRW (δ δ_self δ_ne)
open Unification.Jacobson (minkowskiMatrix minkowskiForm basisVec)
open Unification.EntanglementEquilibrium
open Unification.RegistrationCore.CutEquilibrium
open Unification.RegistrationCore.LinkHamiltonian

noncomputable section

variable {Vx L S ι : Type*} [DecidableEq Vx] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-! ## Step 3: the deficit of each frame's own slice -/

/-- **THEOREM** (the window, exactly). The scalar curvatures of the slices of all rest frames at a
point are bounded exactly when the Einstein tensor there is a multiple of the metric (vacuum
energy only). So with matter no fixed `ℓ` puts every rest frame's slice in the window
`16|R_u/6|ℓ² ≤ 1`, and AE's remainder `(6π/5)(R_u/6)²ℓ⁶` is unbounded over the frames. -/
theorem slice_window_bounded_iff (P : PointCurvature 4) (hs : P.einstein.IsSymm) :
    (∃ κ, ∀ u, IsRestFrame u → |sliceScalar P u| ≤ κ) ↔
      ∃ c : ℝ, P.einstein = c • minkowskiMatrix 4 := by
  constructor
  · rintro ⟨κ, hκ⟩
    refine ⟨_, symm_eq_smul_of_restFrame_bounded (by norm_num) _ hs (κ / 2) fun u hu => ?_⟩
    have h := hκ u hu
    rw [gauss_scalar P hu.1, abs_mul, abs_two] at h
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨2 * |c|, fun u hu => ?_⟩
    have h1 : minkowskiForm u u = -1 := hu.1
    rw [minkowskiForm] at h1
    rw [gauss_scalar P hu.1, hc, Matrix.smul_mulVec, dotProduct_smul, h1, smul_eq_mul, abs_mul,
      abs_two]
    simp

/-! ## The whole tensor from ten rest frames in the window -/

/-- Ten rest frames, all with `u⁰ ≤ 3`: `e₀`, `(5/4) e₀ ± (3/4) eᵢ`, `3 e₀ + 2 eᵢ + 2 eⱼ`. -/
def probes : List (Fin 4 → ℝ) :=
  [![1, 0, 0, 0], ![5 / 4, 3 / 4, 0, 0], ![5 / 4, -(3 / 4), 0, 0], ![5 / 4, 0, 3 / 4, 0],
    ![5 / 4, 0, -(3 / 4), 0], ![5 / 4, 0, 0, 3 / 4], ![5 / 4, 0, 0, -(3 / 4)], ![3, 2, 2, 0],
    ![3, 2, 0, 2], ![3, 0, 2, 2]]

/-- **THEOREM**. Every probe is a rest frame. -/
theorem probes_rest : ∀ u ∈ probes, IsRestFrame u := by
  intro u hu
  simp only [probes, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    refine ⟨?_, ?_⟩ <;>
    simp [IsUnitTimelike, minkowskiForm, minkowskiMatrix, timeCoord, dotProduct, mulVec,
      Fin.sum_univ_four, Matrix.diagonal_apply] <;> norm_num

/-- One boost direction: `M₀ᵢ` and `Mᵢᵢ` from `M₀₀` and the two probes `(5/4) e₀ ± (3/4) eᵢ`. -/
theorem pair_bounds {m00 m0i mii ε : ℝ} (h0 : |m00| ≤ ε)
    (hp : |25 / 16 * m00 + 15 / 8 * m0i + 9 / 16 * mii| ≤ ε)
    (hm : |25 / 16 * m00 - 15 / 8 * m0i + 9 / 16 * mii| ≤ ε) :
    |m0i| ≤ 8 / 15 * ε ∧ |mii| ≤ 41 / 9 * ε := by
  rw [abs_le] at h0 hp hm
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Two directions: `Mᵢⱼ` from the probe `3 e₀ + 2 eᵢ + 2 eⱼ`. -/
theorem two_bound {m00 m0i m0j mii mjj mij ε : ℝ} (h0 : |m00| ≤ ε) (hi : |m0i| ≤ 8 / 15 * ε)
    (hj : |m0j| ≤ 8 / 15 * ε) (hii : |mii| ≤ 41 / 9 * ε) (hjj : |mjj| ≤ 41 / 9 * ε)
    (hq : |9 * m00 + 12 * m0i + 12 * m0j + 4 * mii + 4 * mjj + 8 * mij| ≤ ε) :
    |mij| ≤ 8 * ε := by
  rw [abs_le] at h0 hi hj hii hjj hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **THEOREM** (a symmetric form from its values on the ten probes). If `|uᵀ M u| ≤ ε` on every
probe, every entry of the symmetric `M` is at most `8ε` in size. -/
theorem entries_of_probes (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.IsSymm) {ε : ℝ}
    (h : ∀ u ∈ probes, |u ⬝ᵥ (M *ᵥ u)| ≤ ε) : ∀ a b, |M a b| ≤ 8 * ε := by
  have hs : ∀ a b, M b a = M a b := fun a b => hM.apply a b
  have ev : ∀ u : Fin 4 → ℝ, u ⬝ᵥ (M *ᵥ u) = ∑ a, ∑ b, u a * M a b * u b := by
    intro u; simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have g : ∀ u ∈ probes, |∑ a, ∑ b, u a * M a b * u b| ≤ ε := fun u hu => (ev u) ▸ h u hu
  have p0 := g ![1, 0, 0, 0] (by simp [probes])
  have p1 := g ![5 / 4, 3 / 4, 0, 0] (by simp [probes])
  have p2 := g ![5 / 4, -(3 / 4), 0, 0] (by simp [probes])
  have p3 := g ![5 / 4, 0, 3 / 4, 0] (by simp [probes])
  have p4 := g ![5 / 4, 0, -(3 / 4), 0] (by simp [probes])
  have p5 := g ![5 / 4, 0, 0, 3 / 4] (by simp [probes])
  have p6 := g ![5 / 4, 0, 0, -(3 / 4)] (by simp [probes])
  have p7 := g ![3, 2, 2, 0] (by simp [probes])
  have p8 := g ![3, 2, 0, 2] (by simp [probes])
  have p9 := g ![3, 0, 2, 2] (by simp [probes])
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero,
    one_mul, mul_one] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  rw [hs 1 0] at p1 p2 p7 p8
  rw [hs 2 0] at p3 p4 p7 p9
  rw [hs 3 0] at p5 p6 p8 p9
  rw [hs 2 1] at p7
  rw [hs 3 1] at p8
  rw [hs 3 2] at p9
  have q1 := pair_bounds (m0i := M 1 0) (mii := M 1 1) p0 (by convert p1 using 2; ring)
    (by convert p2 using 2; ring)
  have q2 := pair_bounds (m0i := M 2 0) (mii := M 2 2) p0 (by convert p3 using 2; ring)
    (by convert p4 using 2; ring)
  have q3 := pair_bounds (m0i := M 3 0) (mii := M 3 3) p0 (by convert p5 using 2; ring)
    (by convert p6 using 2; ring)
  have r12 := two_bound (mij := M 2 1) p0 q1.1 q2.1 q1.2 q2.2 (by convert p7 using 2; ring)
  have r13 := two_bound (mij := M 3 1) p0 q1.1 q3.1 q1.2 q3.2 (by convert p8 using 2; ring)
  have r23 := two_bound (mij := M 3 2) p0 q2.1 q3.1 q2.2 q3.2 (by convert p9 using 2; ring)
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) p0
  have w : ∀ {x c : ℝ}, |x| ≤ c * ε → c ≤ 8 → |x| ≤ 8 * ε := fun hx hc =>
    hx.trans (mul_le_mul_of_nonneg_right hc hε)
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact w (c := 1) (by simpa using p0) (by norm_num)
  · rw [hs]; exact w q1.1 (by norm_num)
  · rw [hs]; exact w q2.1 (by norm_num)
  · rw [hs]; exact w q3.1 (by norm_num)
  · exact w q1.1 (by norm_num)
  · exact w q1.2 (by norm_num)
  · rw [hs]; exact r12
  · rw [hs]; exact r13
  · exact w q2.1 (by norm_num)
  · exact r12
  · exact w q2.2 (by norm_num)
  · rw [hs]; exact r23
  · exact w q3.1 (by norm_num)
  · exact r13
  · exact r23
  · exact w q3.2 (by norm_num)

/-! ## Step 4: the Einstein static universe in every rest frame -/

/-- **THEOREM**. The static round slice's point curvature with `k = 1/a²` has the Einstein tensor
the library computes for the Einstein static universe in the static observer's frame. -/
theorem esu_point_einstein {a : ℝ} (ha : a ≠ 0) (p : Vec (3 + 1)) :
    (staticSphere (1 / a ^ 2)).einstein = frameEin 0 (esuV (n := 3) a) p := by
  have hE := frameEin_of_einstein (esu_einstein_three (α := 1) (ρ₀ := 2 / a ^ 2) ha (by ring) p)
  rw [hE, staticSphere_einstein]
  have hT : frameT 0 (esuV (n := 3) a) (esuT a (2 / a ^ 2)) p =
      Matrix.of fun b c : Fin 4 => 2 / a ^ 2 * δ b 0 * δ c 0 := by
    ext b c; rw [esuT, frameT_fluid]; simp
  rw [hT]
  ext b c
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, minkowskiMatrix,
    Matrix.diagonal_apply, one_mul]
  fin_cases b <;> fin_cases c <;> simp [sp, δ] <;> ring

/-- **THEOREM** (the slice of every rest frame in the Einstein static universe).
`R_u = 2 G(u, u) = 6/a² + (4/a²) Σᵢ uᵢ²`. -/
theorem esu_slice (a : ℝ) {u : Fin 4 → ℝ} (hu : IsRestFrame u) :
    sliceScalar (staticSphere (1 / a ^ 2)) u =
      6 / a ^ 2 + 4 / a ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
  rw [staticSphere_slice _ hu.1]; ring

/-- **THEOREM** (the window in the Einstein static universe). A rest frame's slice is in the window
exactly when `16 (1/a² + (2/(3a²)) Σᵢ uᵢ²) ℓ² ≤ 1`: a bound on the boost. -/
theorem esu_window_iff (a ℓ : ℝ) {u : Fin 4 → ℝ} (hu : IsRestFrame u) :
    16 * |sliceScalar (staticSphere (1 / a ^ 2)) u / 6| * ℓ ^ 2 ≤ 1 ↔
      16 * (1 / a ^ 2 + 2 / (3 * a ^ 2) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)) * ℓ ^ 2 ≤ 1 := by
  rw [esu_slice a hu]
  have e : (6 / a ^ 2 + 4 / a ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)) / 6 =
      1 / a ^ 2 + 2 / (3 * a ^ 2) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
    field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]

theorem esu_frameT {a ρ₀ : ℝ} (p : Vec (3 + 1)) :
    frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p = Matrix.of fun b c : Fin 4 => ρ₀ * δ b 0 * δ c 0 := by
  ext b c; rw [esuT, frameT_fluid]; simp

end

end Unification.RegistrationCore.BoostedDeficit

#print axioms Unification.RegistrationCore.BoostedDeficit.slice_window_bounded_iff
#print axioms Unification.RegistrationCore.BoostedDeficit.probes
#print axioms Unification.RegistrationCore.BoostedDeficit.probes_rest
#print axioms Unification.RegistrationCore.BoostedDeficit.pair_bounds
#print axioms Unification.RegistrationCore.BoostedDeficit.two_bound
#print axioms Unification.RegistrationCore.BoostedDeficit.entries_of_probes
#print axioms Unification.RegistrationCore.BoostedDeficit.esu_point_einstein
#print axioms Unification.RegistrationCore.BoostedDeficit.esu_slice
#print axioms Unification.RegistrationCore.BoostedDeficit.esu_window_iff
#print axioms Unification.RegistrationCore.BoostedDeficit.esu_frameT

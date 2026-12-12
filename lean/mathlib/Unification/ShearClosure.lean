import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Delayed information in a periodic viscous shear

Use the velocity (U(y,t), 0, W(x,y,t)), independent of z, at constant
pressure. U follows the heat equation. W is transported by U and diffuses.
For a single horizontal harmonic the two samples x = 0 and x = π/2
are the two quadratures. We test the weak equation against real waves.

The time results take the tested equation as a hypothesis. Existence of
the smooth shear and passage from the strong to the weak equation are
external to this file. See docs/SHEAR_CLOSURE.md.
-/
namespace Unification.ShearClosure
open Real Filter Set Topology MeasureTheory
noncomputable section

abbrev Field2 := ℝ → ℝ → ℝ

def angle (N : ℕ) (j : ℤ) (y : ℝ) := (j:ℝ) * (N*y + π/2)
def wave (N : ℕ) (j : ℤ) : Field2 := fun x y => cos (x + angle N j y)
def decay (ν : ℝ) (N : ℕ) (t : ℝ) := exp (-(ν*N^2)*t)
def shear (ν : ℝ) (N : ℕ) (t y : ℝ) := 2 * decay ν N t * cos (N*y)

theorem decay_deriv (ν : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (decay ν N) (-(ν*N^2) * decay ν N t) t := by
  have he := ((hasDerivAt_id' t).const_mul (-(ν*N^2))).exp
  rw [mul_one,mul_comm (exp _)] at he
  exact he

theorem heat (ν : ℝ) (N : ℕ) (t y : ℝ) :
    deriv (fun s => shear ν N s y) t = ν * deriv (deriv (shear ν N t)) y := by
  have h (r : ℝ) := (hasDerivAt_id' r).const_mul (N:ℝ)
  have h1 : deriv (shear ν N t) = fun r => 2 * decay ν N t * (-sin (N*r) * N) := by
    ext r
    unfold shear
    simpa only [mul_one] using ((h r).cos.const_mul (2 * decay ν N t)).deriv
  have h2 := (((h y).sin.neg.mul_const (N:ℝ)).const_mul (2 * decay ν N t)).deriv
  have h3 := (((decay_deriv ν N t).const_mul 2).mul_const (cos (N*y))).deriv
  rw [h1]
  simp only [Pi.neg_def] at h2
  unfold shear
  rw [h2,h3]
  ring

def testOp (ν : ℝ) (N : ℕ) (t : ℝ) (f : Field2) : Field2 := fun x y =>
  ν * (deriv (deriv (fun r => f r y)) x + deriv (deriv (f x)) y) +
    shear ν N t y * deriv (fun r => f r y) x

theorem wave_derivs (N : ℕ) (j : ℤ) (x y : ℝ) :
    deriv (fun r => wave N j r y) x = -sin (x + angle N j y) ∧
    deriv (deriv (fun r => wave N j r y)) x = -wave N j x y ∧
    deriv (deriv (wave N j x)) y = -((j:ℝ)*N)^2 * wave N j x y := by
  have hy (r : ℝ) : HasDerivAt (fun z => x + angle N j z) ((j:ℝ)*N) r := by
    simpa [angle] using (((((hasDerivAt_id' r).const_mul (N:ℝ)).add_const
      (π/2)).const_mul (j:ℝ)).const_add x)
  have h1 : deriv (fun r => wave N j r y) = fun r => -sin (r + angle N j y) := by
    ext r
    simp [wave]
  have h2 : deriv (wave N j x) = fun r => -sin (x + angle N j r) * ((j:ℝ)*N) :=
    funext fun r => (hy r).cos.deriv
  rw [h1,h2]
  refine ⟨rfl,?_,?_⟩
  · simp [wave]
  · have he := ((hy y).sin.neg.mul_const ((j:ℝ)*N)).deriv
    simp only [Pi.neg_def] at he
    rw [he]
    unfold wave
    ring

theorem transport (N : ℕ) (j : ℤ) (x y : ℝ) :
    2 * cos (N*y) * -sin (x + angle N j y) =
      wave N (j+1) x y - wave N (j-1) x y := by
  have ep : x + angle N (j+1) y = x + angle N j y + N*y + π/2 := by
    unfold angle; push_cast; ring
  have em : x + angle N (j-1) y = x + angle N j y - N*y - π/2 := by
    unfold angle; push_cast; ring
  unfold wave
  rw [ep,em,cos_add_pi_div_two,cos_sub_pi_div_two,
    sin_add (x + angle N j y) (N*y),sin_sub (x + angle N j y) (N*y)]
  ring

def rate (ν : ℝ) (N : ℕ) (j : ℤ) := ν * (1 + ((j:ℝ)*N)^2)

theorem adjoint (ν : ℝ) (N : ℕ) (t : ℝ) (j : ℤ) :
    testOp ν N t (wave N j) =
      (-rate ν N j) • wave N j + decay ν N t • (wave N (j+1) - wave N (j-1)) := by
  ext x y
  obtain ⟨d1,d2,d3⟩ := wave_derivs N j x y
  simp only [testOp,d1,d2,d3,shear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,← transport,rate]
  ring

def prod (w f : Field2) (y : ℝ) :=
  w 0 y * f 0 y + w (π/2) y * f (π/2) y

def coeff (w f : Field2) : ℝ := (∫ y in (0:ℝ)..2*π, prod w f y) / (2*π)

theorem orthogonal {N : ℕ} (hN : 0 < N) (m j : ℤ) :
    coeff (wave N m) (wave N j) = if j = m then 1 else 0 := by
  have h : prod (wave N m) (wave N j) =
      fun y => cos (angle N (m-j) y) := by
    ext y
    simp only [prod,wave,zero_add,add_comm (π/2),cos_add_pi_div_two,neg_mul_neg]
    rw [show angle N (m-j) y = angle N m y - angle N j y by
      unfold angle; push_cast; ring,cos_sub]
  rw [coeff,h]
  split
  next he =>
    subst j
    simp [angle,Real.pi_ne_zero]
  next he =>
    let k := m-j
    let c := (k:ℝ)*N
    have hn : c ≠ 0 := mul_ne_zero (by exact_mod_cast (sub_ne_zero.mpr (Ne.symm he)))
      (by exact_mod_cast hN.ne')
    have hd (y : ℝ) : HasDerivAt (fun r => sin (angle N k r) / c) (cos (angle N k y)) y := by
      have hp : HasDerivAt (angle N k) c y := by
        unfold angle c
        simpa only [mul_one] using ((((hasDerivAt_id' y).const_mul (N:ℝ)).add_const
          (π/2)).const_mul (k:ℝ))
      simpa [Function.comp_def,mul_div_cancel_right₀ _ hn] using hp.sin.div_const c
    have hi : Continuous (fun y => cos (angle N k y)) := by unfold angle; fun_prop
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hi.intervalIntegrable (0:ℝ) (2*π))
    have e : angle N k (2*π) = angle N k 0 + ((k * N : ℤ) : ℝ)*(2*π) := by
      unfold angle; push_cast; ring
    rw [e,sin_add_int_mul_two_pi,sub_self] at hh
    exact (congrArg (fun v => v / (2*π)) hh).trans (zero_div _)

/-- Weak equation for the first horizontal harmonic. Advection is on
the test function, so the transport term has a plus sign. -/
def Tested (ν : ℝ) (N : ℕ) (w : ℝ → Field2) : Prop :=
  ∀ t ≥ 0, (∀ x, Continuous (w t x)) ∧ ∀ j : ℤ,
    HasDerivWithinAt (fun s => coeff (w s) (wave N j))
      (coeff (w t) (testOp ν N t (wave N j))) (Ici 0) t

abbrev Modes := ℝ → ℤ → ℝ

def Evolves (ν : ℝ) (N : ℕ) (b : Modes) : Prop :=
  ∀ t ≥ 0, ∀ j, HasDerivWithinAt (fun s => b s j)
    (-rate ν N j * b t j + decay ν N t * (b t (j+1) - b t (j-1))) (Ici 0) t

def modes (N : ℕ) (w : ℝ → Field2) : Modes := fun t j => coeff (w t) (wave N j)

theorem test_coeff (ν : ℝ) (N : ℕ) (t : ℝ) (w : Field2) (hw : ∀ x, Continuous (w x))
    (j : ℤ) :
    coeff w (testOp ν N t (wave N j)) =
      -rate ν N j * coeff w (wave N j) +
        decay ν N t * (coeff w (wave N (j+1)) - coeff w (wave N (j-1))) := by
  have hc (i : ℤ) : IntervalIntegrable (prod w (wave N i)) volume (0:ℝ) (2*π) := by
    apply Continuous.intervalIntegrable
    unfold prod wave angle
    fun_prop
  have he : prod w (testOp ν N t (wave N j)) =
      fun y => -rate ν N j * prod w (wave N j) y + decay ν N t *
        (prod w (wave N (j+1)) y - prod w (wave N (j-1)) y) := by
    ext y
    rw [adjoint]
    simp only [prod,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hd : IntervalIntegrable (fun y => prod w (wave N (j+1)) y - prod w (wave N (j-1)) y)
      volume 0 (2*π) := (hc _).sub (hc _)
  unfold coeff
  rw [he,intervalIntegral.integral_add ((hc j).const_mul _) (hd.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc _) (hc _)]
  ring

theorem weak_to_modes {ν : ℝ} {N : ℕ} {w : ℝ → Field2} (hw : Tested ν N w) :
    Evolves ν N (modes N w) := by
  intro t ht j
  have h := (hw t ht).2 j
  rw [test_coeff ν N t (w t) (hw t ht).1] at h
  exact h

theorem initial_wave {N : ℕ} (hn : 0 < N) (m : ℕ) (s : ℝ) {w : ℝ → Field2}
    (hi : w 0 = s • wave N m) (j : ℤ) :
    modes N w 0 j = if j = m then s else 0 := by
  have he : prod (w 0) (wave N j) = fun y => s * prod (wave N m) (wave N j) y := by
    ext y
    rw [hi]
    simp only [prod,Pi.smul_apply,smul_eq_mul]
    ring
  have hh : modes N w 0 j = s * coeff (wave N m) (wave N j) := by
    unfold modes coeff
    rw [he,intervalIntegral.integral_const_mul]
    ring
  rw [hh,orthogonal hn]
  split <;> simp

/-! Include powers of the decaying shear amplitude in the state.
Then the differentiation rule has constant coefficients. -/
abbrev Ladder := ℕ → ℤ → ℝ

def weight (ν : ℝ) (N p : ℕ) (t : ℝ) := exp (-(ν*N^2*p)*t)
def lift (ν : ℝ) (N : ℕ) (b : Modes) (t : ℝ) : Ladder :=
  fun p j => weight ν N p t * b t j

def step (ν : ℝ) (N : ℕ) (v : Ladder) : Ladder := fun p j =>
  -(ν*N^2*p + rate ν N j) * v p j + (v (p+1) (j+1) - v (p+1) (j-1))

def jet (ν : ℝ) (N : ℕ) (v : Ladder) : ℕ → Ladder
  | 0 => v
  | n+1 => step ν N (jet ν N v n)

theorem lift_deriv {ν : ℝ} {N : ℕ} {b : Modes} (h : Evolves ν N b)
    (t : ℝ) (ht : 0 ≤ t) (p : ℕ) (j : ℤ) :
    HasDerivWithinAt (fun s => lift ν N b s p j)
      (step ν N (lift ν N b t) p j) (Ici 0) t := by
  have hd : HasDerivAt (weight ν N p) (-(ν*N^2*p) * weight ν N p t) t := by
    have he := ((hasDerivAt_id' t).const_mul (-(ν*N^2*p))).exp
    rw [mul_one,mul_comm (exp _)] at he
    exact he
  have he : weight ν N (p+1) t = weight ν N p t * decay ν N t := by
    unfold weight decay
    rw [← exp_add]
    push_cast
    congr 1
    ring
  convert hd.hasDerivWithinAt.mul (h t ht j) using 1
  · rfl
  · unfold step lift
    rw [he]
    ring

theorem jet_deriv {ν : ℝ} {N : ℕ} {b : Modes} (h : Evolves ν N b)
    (t : ℝ) (ht : 0 ≤ t) (k p : ℕ) (j : ℤ) :
    HasDerivWithinAt (fun s => jet ν N (lift ν N b s) k p j)
      (jet ν N (lift ν N b t) (k+1) p j) (Ici 0) t := by
  induction k generalizing p j with
  | zero => exact lift_deriv h t ht p j
  | succ k ih =>
    simpa only [jet,step,Pi.add_def,Pi.sub_def] using
      ((ih p j).const_mul (-(ν*N^2*p + rate ν N j))).add
        ((ih (p+1) (j+1)).sub (ih (p+1) (j-1)))

theorem measured_jet {ν : ℝ} {N : ℕ} {b : Modes} (h : Evolves ν N b)
    (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (j : ℤ) :
    iteratedDerivWithin k (fun s => b s j) (Ici 0) t =
      jet ν N (lift ν N b t) k 0 j := by
  induction k generalizing t with
  | zero => simp [jet,lift,weight]
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    exact ((jet_deriv h t ht k 0 j).congr (fun s hs => ih s hs) (ih t ht)).derivWithin
      (uniqueDiffOn_Ici 0 t ht)

/-- The unique shortest path to m is the sequence of k upward shifts.
Neither diagonal damping nor a downward shift contributes on this front. -/
theorem front (ν : ℝ) (N : ℕ) (m : ℤ) (a : ℝ) (v : Ladder)
    (hv : ∀ p j, v p j = if j = m then a else 0)
    (k p : ℕ) (j : ℤ) (hj : j + k ≤ m) :
    jet ν N v k p j = if j + k = m then a else 0 := by
  induction k generalizing p j with
  | zero => simpa [jet] using hv p j
  | succ k ih =>
    rw [jet, step,ih p j (by omega),ih (p+1) (j+1) (by omega),ih (p+1) (j-1) (by omega)]
    rw [ite_eq_right (by omega : j + (k:ℤ) ≠ m),ite_eq_right (by omega : j-1 + (k:ℤ) ≠ m)]
    rw [show j+1+(k:ℤ) = j+((k+1:ℕ):ℤ) by omega]
    ring

def reading (N : ℕ) (w : ℝ → Field2) (t : ℝ) := modes N w t 0

theorem first_signal {ν : ℝ} {N m : ℕ} (hn : 0 < N) {a : ℝ} {w : ℝ → Field2}
    (hw : Tested ν N w) (hi : w 0 = a • wave N m)
    (k : ℕ) (hk : k ≤ m) :
    iteratedDerivWithin k (reading N w) (Ici 0) 0 = if k = m then a else 0 := by
  have hv (p : ℕ) (j : ℤ) : lift ν N (modes N w) 0 p j = if j = m then a else 0 := by
    simp only [lift,weight,mul_zero,exp_zero,one_mul,initial_wave hn m a hi]
  unfold reading
  rw [measured_jet (weak_to_modes hw) k 0 le_rfl 0,
    front ν N m a _ hv k 0 0 (by omega)]
  simp

/-- Two opposite high waves have identical lower derivatives at the
detector but give different readings inside every positive time window. -/
theorem separate {ν : ℝ} {N m : ℕ} (hn : 0 < N) (hm : 0 < m)
    {u v : ℝ → Field2} (hu : Tested ν N u) (hv : Tested ν N v)
    (iu : u 0 = (1:ℝ) • wave N m) (iv : v 0 = (-1:ℝ) • wave N m) :
    (∀ k < m, iteratedDerivWithin k (reading N u) (Ici 0) 0 =
      iteratedDerivWithin k (reading N v) (Ici 0) 0) ∧
    (∀ T > 0, ∃ t ∈ Ioo 0 T, reading N u t ≠ reading N v t) := by
  have eq (k : ℕ) (hk : k < m) :
      iteratedDerivWithin k (reading N u) (Ici 0) 0 =
      iteratedDerivWithin k (reading N v) (Ici 0) 0 := by
    rw [first_signal hn hu iu k hk.le,first_signal hn hv iv k hk.le,ite_eq_right hk.ne,ite_eq_right hk.ne]
  refine ⟨eq,?_⟩
  intro T ht
  by_contra! h
  have e0 : reading N u 0 = reading N v 0 := by simpa using eq 0 hm
  have ev : reading N u =ᶠ[𝓝[Ici 0] 0] reading N v := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with t h0 hT
    rcases (mem_Ici.mp h0).eq_or_lt with he | he
    · exact he ▸ e0
    · exact h t ⟨he,hT⟩
  have he := ev.iteratedDerivWithin_eq (n := m) e0
  rw [first_signal hn hu iu m le_rfl,first_signal hn hv iv m le_rfl] at he
  norm_num at he

/-- The missing quantity at the entrance is an off-diagonal flux.
Knowing it and the retained coefficient suffices for the next derivative. -/
theorem entrance {ν : ℝ} {N : ℕ} {b : Modes} (h : Evolves ν N b)
    (t : ℝ) (ht : 0 ≤ t) :
    derivWithin (fun s => b s 0) (Ici 0) t =
      -ν * b t 0 + decay ν N t * (b t 1 - b t (-1)) := by
  simpa [rate] using (h t ht 0).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- With a uniform bound on the two neighbours, the decaying horizontal
shear limits the total effect on the observed coefficient. -/
theorem damped_response {ν : ℝ} {N : ℕ} {b : Modes} (hν : 0 < ν) (hn : 0 < N)
    (h : Evolves ν N b) (hz : b 0 0 = 0) (B : ℝ) (hb : 0 ≤ B)
    (hd : ∀ t ≥ 0, |b t 1 - b t (-1)| ≤ B) (t : ℝ) (ht : 0 ≤ t) :
    |b t 0| ≤ B * (1 - decay ν N t) / (ν*N^2) := by
  let C := ν*(N:ℝ)^2
  have hc : 0 < C := by unfold C; positivity
  let g := fun s => B * (1 - decay ν N s) / C
  have hg (s : ℝ) : HasDerivAt g (B * decay ν N s) s := by
    have he := (((hasDerivAt_const s (1:ℝ)).sub (decay_deriv ν N s)).const_mul B).div_const C
    have e : B * (0 - -(ν * (N:ℝ)^2) * decay ν N s) / C = B * decay ν N s := by
      rw [div_eq_iff hc.ne']
      unfold C
      ring
    rw [e] at he
    exact he
  have hg0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ g s := by
    have hle : decay ν N s ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc.le) hs)
    exact div_nonneg (mul_nonneg hb (sub_nonneg.mpr hle)) hc.le
  have aux (r : ℝ) (hr : ∀ s ≥ 0, r * (b s 1 - b s (-1)) ≤ B) : r * b t 0 ≤ g t := by
    let F := fun s => exp (ν*s) * (r * b s 0 - g s)
    let D := fun s => exp (ν*s) * (decay ν N s * (r * (b s 1 - b s (-1)) - B) - ν*g s)
    have hf (s : ℝ) (hs : s ∈ Ici (0:ℝ)) : HasDerivWithinAt F (D s) (Ici 0) s := by
      have he : HasDerivWithinAt (fun z => b z 0)
          (-ν * b s 0 + decay ν N s * (b s 1 - b s (-1))) (Ici 0) s := by
        simpa [rate] using h s hs 0
      have hh := ((hasDerivAt_id' s).const_mul ν).exp.hasDerivWithinAt.mul
        ((he.const_mul r).sub (hg s).hasDerivWithinAt)
      convert hh using 1
      unfold D
      simp only [Pi.sub_apply]
      ring
    have ha : AntitoneOn F (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun s hs => (hf s hs).continuousWithinAt)
        (fun s hs => (hf s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
      intro s hs
      have hs' := interior_subset hs
      rw [((hf s hs').hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
          (sub_nonpos.mpr (hr s hs'))).trans (mul_nonneg hν.le (hg0 s hs'))))
    have h0 : F 0 = 0 := by simp [F,g,decay,hz]
    have hl : F t ≤ 0 := (ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht).trans_eq h0
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hl (exp_pos _))
  have hp := aux 1 fun s hs => by simpa only [one_mul] using (abs_le.mp (hd s hs)).2
  have hm := aux (-1) fun s hs => by linarith [(abs_le.mp (hd s hs)).1]
  change |b t 0| ≤ g t
  rw [abs_le]
  constructor <;> linarith
/-- A direct counterexample at the level of the projected vector field.
No existence assumption on a trajectory is used here. -/
theorem hidden_stress {N : ℕ} (hn : 0 < N) (ν s : ℝ) :
    coeff (s • wave N 1) (wave N 0) = 0 ∧
    coeff (s • wave N 1) (testOp ν N 0 (wave N 0)) = s := by
  have hi (j : ℤ) : coeff (s • wave N 1) (wave N j) = if j = 1 then s else 0 := by
    simpa only [modes, Nat.cast_one] using initial_wave hn 1 s
      (w := fun _ => s • wave N 1) (by simp) j
  have hc (x : ℝ) : Continuous ((s • wave N 1) x) := by
    change Continuous (fun y => s * cos (x + angle N 1 y))
    unfold angle
    fun_prop
  rw [test_coeff ν N 0 _ hc]
  norm_num [hi,decay]

theorem no_instantaneous_law {N : ℕ} (hn : 0 < N) (ν : ℝ) :
    ¬ ∃ f : ℝ → ℝ, ∀ s : ℝ, |s| = 1 →
      f (coeff (s • wave N 1) (wave N 0)) =
        coeff (s • wave N 1) (testOp ν N 0 (wave N 0)) := by
  rintro ⟨f,h⟩
  have eq (s : ℝ) (hs : |s| = 1) : f 0 = s := by
    have hh := h s hs
    rw [(hidden_stress hn ν s).1,(hidden_stress hn ν s).2] at hh
    exact hh
  linarith [eq 1 (by norm_num),eq (-1) (by norm_num)]

/-- At arbitrarily fine shear scales a fixed slope discrepancy is
compatible with uniformly close readings. Here the hypothesis is a bound
on the neighbouring modes of each tested solution, uniform in N and t. -/
theorem slope_and_resolution {ν ε : ℝ} (hν : 0 < ν) (he : 0 < ε) :
    ∃ n : ℕ, ∀ N ≥ n, ∀ u v : ℝ → Field2, Tested ν N u → Tested ν N v →
      u 0 = (1:ℝ) • wave N 1 → v 0 = (-1:ℝ) • wave N 1 →
      (∀ t ≥ 0, |modes N u t 1 - modes N u t (-1)| ≤ 2) →
      (∀ t ≥ 0, |modes N v t 1 - modes N v t (-1)| ≤ 2) →
      (derivWithin (reading N u) (Ici 0) 0 - derivWithin (reading N v) (Ici 0) 0 = 2 ∧
       ∀ t ≥ 0, |reading N u t - reading N v t| < ε) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4 / (ε * ν))
  refine ⟨n+1,?_⟩
  intro N hN u v hu hv iu iv bu bv
  have hp : 0 < N := by omega
  have hs : (4:ℝ) / (ν*N^2) < ε := by
    have hl : (n:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (show n ≤ N^2 by nlinarith)
    have hh := (div_lt_iff₀ (by positivity : 0 < ε * ν)).mp (hn.trans_le hl)
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < ν*N^2)]
    linarith
  have aux (w : ℝ → Field2) (s : ℝ) (hw : Tested ν N w) (iw : w 0 = s • wave N 1)
      (bw : ∀ t ≥ 0, |modes N w t 1 - modes N w t (-1)| ≤ 2) :
      derivWithin (reading N w) (Ici 0) 0 = s ∧
      ∀ t ≥ 0, |reading N w t| ≤ 2 / (ν*N^2) := by
    have hi := initial_wave hp 1 s (w := w) (by simpa using iw)
    have hz : modes N w 0 0 = 0 := by simpa using hi 0
    constructor
    · unfold reading
      rw [entrance (weak_to_modes hw) 0 le_rfl]
      simp [hi,decay]
    · intro t ht
      apply (damped_response hν hp (weak_to_modes hw) hz 2 (by norm_num) bw t ht).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold decay
      linarith [exp_pos (-(ν * (N:ℝ)^2) * t)]
  obtain ⟨du,au⟩ := aux u 1 hu iu bu
  obtain ⟨dv,av⟩ := aux v (-1) hv iv bv
  refine ⟨by rw [du,dv]; norm_num,?_⟩
  intro t ht
  apply (abs_sub _ _).trans_lt
  have hsum := add_le_add (au t ht) (av t ht)
  rw [← add_div,show (2:ℝ)+2 = 4 by norm_num] at hsum
  exact hsum.trans_lt hs

end
end Unification.ShearClosure

#print axioms Unification.ShearClosure.decay_deriv
#print axioms Unification.ShearClosure.heat
#print axioms Unification.ShearClosure.wave_derivs
#print axioms Unification.ShearClosure.transport
#print axioms Unification.ShearClosure.adjoint
#print axioms Unification.ShearClosure.orthogonal
#print axioms Unification.ShearClosure.test_coeff
#print axioms Unification.ShearClosure.weak_to_modes
#print axioms Unification.ShearClosure.initial_wave
#print axioms Unification.ShearClosure.lift_deriv
#print axioms Unification.ShearClosure.jet_deriv
#print axioms Unification.ShearClosure.measured_jet
#print axioms Unification.ShearClosure.front
#print axioms Unification.ShearClosure.first_signal
#print axioms Unification.ShearClosure.separate
#print axioms Unification.ShearClosure.entrance
#print axioms Unification.ShearClosure.damped_response
#print axioms Unification.ShearClosure.hidden_stress
#print axioms Unification.ShearClosure.no_instantaneous_law
#print axioms Unification.ShearClosure.slope_and_resolution

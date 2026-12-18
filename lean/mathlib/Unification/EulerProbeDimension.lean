import Unification.AdvectedEulerSensor
import Unification.TimeInfiniteD
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# State dimension from one Euler probe

One bounded Euler shear has an infinite-dimensional closure of simultaneous
spatial samples in a countable product metric. At whole turns, transport reads
these samples at one point over a bounded interval of delays selected by log
prime ratios. The signal is sin(t sin t). Absolute time alone generates it.

The earlier interpolation result varies the initial transverse profile and
gives exact finite records. The single-run theorem uses arbitrarily late
starts and closure. The field is independent of z, with no uniform gradient
cutoff in time. No claim about a turbulent cascade is made.
-/
namespace Unification.EulerProbeDimension
open Real MeasureTheory
noncomputable section

/-- A single unknown transverse profile. The prefactor fixes f(0) and f'(0). -/
def profile (P : Polynomial ℝ) (x : ℝ) :=
  sin (x + (1 - cos x) * P.eval (cos x))

theorem profile_diff (P : Polynomial ℝ) : Differentiable ℝ (profile P) :=
  (differentiable_id.add ((differentiable_const (1 : ℝ) |>.sub differentiable_cos).mul
    (P.differentiable.comp differentiable_cos))).sin

theorem profile_periodic (P : Polynomial ℝ) : Function.Periodic (profile P) (2 * π) := by
  intro x
  unfold profile
  rw [cos_add_two_pi, add_right_comm, sin_add_two_pi]

theorem pinned (P : Polynomial ℝ) :
    profile P 0 = 0 ∧ HasDerivAt (profile P) 1 0 := by
  constructor
  · simp [profile]
  have h := ((hasDerivAt_id' (0 : ℝ)).add
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_cos 0)).mul
      ((P.differentiableAt (x := cos 0)).hasDerivAt.comp 0 (hasDerivAt_cos 0)))).sin
  unfold profile
  simpa [Function.comp_def, Pi.add_def, Pi.sub_def, Pi.mul_def] using h

/-- (u₁,u₂) is the unit drift shear in AdvectedEulerSensor. -/
def vertical (P : Polynomial ℝ) (t x y : ℝ) :=
  sin (y - t * profile P (x - t))

def flow (P : Polynomial ℝ) (t x y _z : ℝ) : ℝ × ℝ × ℝ :=
  (1, profile P (x - t), vertical P t x y)

/-- Divergence and all three material derivatives, at constant pressure. -/
def Euler (u : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ t x y z,
    deriv (fun X => (u t X y z).1) x +
    deriv (fun Y => (u t x Y z).2.1) y +
    deriv (fun Z => (u t x y Z).2.2) z = 0 ∧
    ∀ c ∈ ([Prod.fst, fun v => v.2.1, fun v => v.2.2] : List (ℝ × ℝ × ℝ → ℝ)),
      deriv (fun T => c (u T x y z)) t +
      (u t x y z).1 * deriv (fun X => c (u t X y z)) x +
      (u t x y z).2.1 * deriv (fun Y => c (u t x Y z)) y +
      (u t x y z).2.2 * deriv (fun Z => c (u t x y Z)) z = 0

theorem vertical_dx (P : Polynomial ℝ) (t x y : ℝ) :
    deriv (fun X => vertical P t X y) x =
    cos (y - t * profile P (x-t)) * (-(t * deriv (profile P) (x-t))) := by
  have h := ((hasDerivAt_const x y).sub
    ((((profile_diff P) (x-t)).hasDerivAt.comp x
      ((hasDerivAt_id' x).sub_const t)).const_mul t)).sin
  simpa [vertical, Function.comp_def, Pi.sub_def] using h.deriv

theorem vertical_transport (P : Polynomial ℝ) (t x y : ℝ) :
    deriv (fun T => vertical P T x y) t + deriv (fun X => vertical P t X y) x +
      profile P (x-t) * deriv (vertical P t x) y = 0 := by
  have ht := ((hasDerivAt_const t y).sub ((hasDerivAt_id' t).mul
    (((profile_diff P) (x-t)).hasDerivAt.comp t
      ((hasDerivAt_const t x).sub (hasDerivAt_id' t))))).sin
  have hy := ((hasDerivAt_id' y).sub_const (t * profile P (x-t))).sin
  rw [vertical_dx]
  unfold vertical
  simp only [Function.comp_def, Pi.sub_def, Pi.mul_def] at ht
  rw [ht.deriv,hy.deriv]
  ring

theorem solves_euler (P : Polynomial ℝ) : Euler (flow P) := by
  intro t x y z
  have h := (AdvectedEulerSensor.advected_shear_euler 1 0 (profile_diff P) t x y).2.2
  simp [AdvectedEulerSensor.velocity] at h
  constructor
  · simp [flow]
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp [flow]
  · simpa [flow] using h
  · simpa [flow] using vertical_transport P t x y

theorem periodic (P : Polynomial ℝ) (t x y z : ℝ) :
    flow P t (x + 2*π) y z = flow P t x y z ∧
    flow P t x (y + 2*π) z = flow P t x y z ∧
    flow P t x y (z + 2*π) = flow P t x y z := by
  simp [flow, vertical, show x + 2*π - t = x - t + 2*π by ring, profile_periodic P _,
    show ∀ a : ℝ, y + 2*π - a = y - a + 2*π by intro; ring, sin_add_two_pi]

theorem bounded (P : Polynomial ℝ) (t x y z : ℝ) :
    |(flow P t x y z).1| ≤ 1 ∧ |(flow P t x y z).2.1| ≤ 1 ∧
    |(flow P t x y z).2.2| ≤ 1 :=
  ⟨(abs_one : |(1 : ℝ)| = 1).le, abs_sin_le_one _, abs_sin_le_one _⟩

theorem same_initial_vertical (P : Polynomial ℝ) (x y z : ℝ) :
    (flow P 0 x y z).2.2 = sin y := by simp [flow,vertical]

/-- Exact growth on the moving line x = t, y = 0. -/
theorem gradient (P : Polynomial ℝ) (t : ℝ) :
    deriv (fun X => vertical P t X 0) t = -t := by
  rw [vertical_dx]
  simp [(pinned P).1, (pinned P).2.deriv]


/-- One scalar readout at the same spatial point for every run. -/
def probe (P : Polynomial ℝ) (t : ℝ) := (flow P t 0 0 0).2.2

def window := Set.Ioo (π/2) π

def target (t v : ℝ) := (t - arcsin (arcsin v / t)) / (1 - cos t)

theorem read_target {P : Polynomial ℝ} {t v : ℝ} (ht : t ∈ window) (hv : |v| ≤ 1)
    (hP : P.eval (cos t) = target t v) : probe P t = v := by
  obtain ⟨ht₁,ht₂⟩ := ht
  have ht0 : 0 < t := by linarith [pi_pos]
  have hc : 1 - cos t ≠ 0 := by
    have h := strictAntiOn_cos (Set.left_mem_Icc.mpr pi_pos.le)
      (show t ∈ Set.Icc 0 π from ⟨ht0.le, ht₂.le⟩) ht0
    rw [cos_zero] at h
    exact sub_ne_zero.mpr h.ne'
  have lo : -1 ≤ arcsin v / t :=
    (le_div_iff₀ ht0).mpr (by linarith [neg_pi_div_two_le_arcsin v])
  have hi : arcsin v / t ≤ 1 :=
    (div_le_iff₀ ht0).mpr (by linarith [arcsin_le_pi_div_two v])
  have eq : profile P (-t) = -(arcsin v / t) := by
    unfold profile
    rw [cos_neg,hP,target,mul_div_cancel₀ _ hc,
      show -t + (t - arcsin (arcsin v / t)) = -arcsin (arcsin v / t) by ring,
      sin_neg,sin_arcsin lo hi]
  unfold probe flow vertical
  dsimp
  rw [zero_sub,zero_sub,eq,mul_neg,mul_div_cancel₀ _ ht0.ne',neg_neg]
  exact sin_arcsin (abs_le.mp hv).1 (abs_le.mp hv).2

variable {n : ℕ}

/-- Every finite bounded record at distinct delays in `window` can be prepared by varying only the
initial shear. -/
theorem prescribe (t : Fin n → ℝ) (ht : ∀ i, t i ∈ window) (inj : Function.Injective t)
    (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    ∃ P : Polynomial ℝ, ∀ i, probe P (t i) = v i := by
  let nodes := fun i => cos (t i)
  have hI : ∀ i, t i ∈ Set.Icc 0 π := fun i =>
    ⟨(half_pos pi_pos).le.trans (ht i).1.le,(ht i).2.le⟩
  have hnodes : Function.Injective nodes := fun i j he =>
    inj (strictAntiOn_cos.injOn (hI i) (hI j) he)
  let r := fun i => target (t i) (v i)
  refine ⟨Lagrange.interpolate Finset.univ nodes r, fun i =>
    read_target (ht i) (hv i) ?_⟩
  exact Lagrange.eval_interpolate_at_node r hnodes.injOn (Finset.mem_univ i)

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S]

/-- Even a nonlinear decoder with a different local Lipschitz constant for each
state and sample schedule must have at least n dimensions for n samples. -/
theorem samples_le_dim (t : Fin n → ℝ) (ht : ∀ i, t i ∈ window) (inj : Function.Injective t)
    (decode : S → Fin n → ℝ) (reg : LocallyLipschitz decode)
    (covers : ∀ P, ∃ s, ∀ i, decode s i = probe P (t i)) :
    (n : ENNReal) ≤ dimH (Set.univ : Set S) := by
  have h : Metric.ball (0 : Fin n → ℝ) 1 ⊆ Set.range decode := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hv' : ∀ i, |v i| ≤ 1 := fun i => by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm v i).trans hv.le
    obtain ⟨P,hP⟩ := prescribe t ht inj v hv'
    obtain ⟨s,hs⟩ := covers P
    exact ⟨s,funext fun i => (hs i).trans (hP i)⟩
  rw [← Real.dimH_ball_pi_fin (0 : Fin n → ℝ) zero_lt_one]
  exact (dimH_mono h).trans (dimH_range_le_of_locally_lipschitzOn reg)

/-- A common state space for the whole experiment. The decoder may choose
a separate representing state even after the sample times have been fixed. -/
theorem upstream_dimension
    (models : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ window) → Function.Injective t →
      ∃ decode : S → Fin n → ℝ, LocallyLipschitz decode ∧
        ∀ P, ∃ s, ∀ i, decode s i = probe P (t i)) :
    dimH (Set.univ : Set S) = ⊤ := by
  by_contra h
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h
  let e := (Set.Ioo_infinite (half_lt_self pi_pos)).natEmbedding
  let t := fun i : Fin n => (e i.val).val
  have ht : ∀ i, t i ∈ window := fun i => (e i.val).property
  have inj : Function.Injective t := fun _ _ eq => Fin.val_injective
    (e.injective (Subtype.ext eq))
  obtain ⟨decode,reg,covers⟩ := models n t ht inj
  exact hn.not_ge (samples_le_dim t ht inj decode reg covers)


/-! ## A single run, with the clock reset at an arbitrary late time -/
open TimeInfiniteD Set
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- In the unmodified profile the entire time series is explicit. -/
theorem one_run (s : ℝ) : probe 0 s = sin (s * sin s) := by
  simp [probe,flow,vertical,profile]

def wrap (x : Phase) : ℝ := (AddCircle.equivIco (2*π) 0 x).val

theorem wrap_pi : wrap (π : Phase) = π := by
  unfold wrap
  rw [AddCircle.equivIco_coe_eq (show π ∈ Ico 0 (0 + 2*π) from
    ⟨pi_pos.le, by linarith [pi_pos]⟩)]

theorem wrap_cont : ContinuousAt wrap (π : Phase) := by
  have h : (π : Phase) ≠ ((0:ℝ) : Phase) := by
    rw [AddCircle.coe_zero]
    exact Angle.pi_ne_zero
  exact continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco (2*π) 0 h)

def wave (x : Phase) := sin_periodic.lift x

theorem wave_coe (x : ℝ) : wave (x : Phase) = sin x := sin_periodic.lift_coe x

theorem wave_cont : Continuous wave := Angle.continuous_sin

def freq (p : Nat.Primes) := log (p.val : ℝ)

theorem freq_pos (p : Nat.Primes) : 0 < freq p :=
  log_pos (by exact_mod_cast p.property.one_lt)

def delay (q p : Nat.Primes) := π - arcsin (freq p / freq q)

theorem tune {q p : Nat.Primes} (hp : p.val < q.val) :
    delay q p ∈ window ∧ freq q * sin (delay q p) = freq p := by
  have h : freq p < freq q :=
    log_lt_log (by exact_mod_cast p.property.pos) (by exact_mod_cast hp)
  have a := div_pos (freq_pos p) (freq_pos q)
  have b := (div_lt_one (freq_pos q)).mpr h
  unfold delay
  constructor
  · exact ⟨by linarith [arcsin_lt_pi_div_two.mpr b], by linarith [arcsin_pos.mpr a]⟩
  · rw [sin_pi_sub,sin_arcsin (by linarith) b.le,mul_div_cancel₀ _ (freq_pos q).ne']

/-- Subtract the anchor's phase to go back to a whole turn. -/
def reset (q : Nat.Primes) (s : ℝ) := s * freq q - wrap (primeFlow s q)

theorem reset_zero (q : Nat.Primes) (s : ℝ) : (reset q s : Phase) = 0 := by
  unfold reset wrap
  rw [AddCircle.coe_sub,AddCircle.coe_equivIco]
  exact sub_self _

def readPhase (q : Nat.Primes) (p : Fin n → Nat.Primes) (x : PrimeTorus) (i : Fin n) :=
  wave (x (p i) + (((delay q (p i) - wrap (x q)) * sin (delay q (p i)) : ℝ) : Phase))

theorem read_cont (q : Nat.Primes) (p : Fin n → Nat.Primes) {x : PrimeTorus}
    (hx : x q = (π : Phase)) : ContinuousAt (readPhase q p) x := by
  have hw : ContinuousAt wrap (x q) := hx.symm ▸ wrap_cont
  have h : ContinuousAt (fun y : PrimeTorus => wrap (y q)) x :=
    hw.comp (f := fun y : PrimeTorus => y q) (continuous_apply q).continuousAt
  apply continuousAt_pi.mpr
  intro i
  exact wave_cont.continuousAt.comp ((continuous_apply (p i)).continuousAt.add
    ((AddCircle.continuous_mk' (2*π)).continuousAt.comp
      ((continuousAt_const.sub h).mul continuousAt_const)))

theorem reset_read (q : Nat.Primes) (p : Fin n → Nat.Primes) (hp : ∀ i, (p i).val < q.val)
    (s : ℝ) (i : Fin n) :
    readPhase q p (primeFlow s) i = probe 0 (reset q s + delay q (p i)) := by
  let d := delay q (p i)
  have hs : sin (reset q s + d) = sin d := by
    rw [← wave_coe,AddCircle.coe_add,reset_zero, zero_add,wave_coe]
  rw [one_run, hs]
  change wave (((s * freq (p i) : ℝ) : Phase) +
    (((d - wrap (primeFlow s q)) * sin d : ℝ) : Phase)) = _
  rw [← AddCircle.coe_add,wave_coe]
  congr 1
  have he : freq q * sin d = freq (p i) := (tune (hp i)).2
  change _ = (reset q s + d) * sin d
  unfold reset
  rw [← he]
  ring

def turns (a : ℝ) := {s : ℝ | a ≤ s ∧ (s : Phase) = 0}

/-- At a whole turn, advection reads a spatial sample of the CURRENT state
at the origin a delay later. The sampling location depends only on the delay. -/
theorem upstream_sample {s : ℝ} (hs : (s : Phase) = 0) (d : ℝ) :
    (flow 0 s (-d) (d * sin d) 0).2.2 = probe 0 (s+d) := by
  have h : sin (s + d) = sin d := by
    rw [← wave_coe,AddCircle.coe_add,hs,zero_add,wave_coe]
  have hh : sin (-d - s) = - sin d := by
    rw [show -d - s = -(s+d) by ring,sin_neg,h]
  rw [one_run,h]
  simp only [flow,vertical,profile,Polynomial.eval_zero,mul_zero,add_zero,hh]
  congr 1
  ring

/-- Any simultaneous target on the finitely many delays occurs to arbitrary
precision after any starting time, in the very same Euler solution. -/
theorem turn_cube (q : Nat.Primes) (p : Fin n → Nat.Primes) (hp : ∀ i, (p i).val < q.val)
    (inj : Function.Injective p) (a : ℝ) (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    v ∈ closure ((fun s i => probe 0 (s + delay q (p i))) '' turns a) := by
  let targetPhase := fun i => ((arcsin (v i) - (delay q (p i) - π) *
      sin (delay q (p i)) : ℝ) : Phase)
  let x : PrimeTorus := fun j => if j = q then (π : Phase)
    else Function.extend p targetPhase (fun _ => 0) j
  have hq : x q = (π : Phase) := ite_eq_left rfl
  have hread : readPhase q p x = v := by
    funext i
    have hn : p i ≠ q := fun he => (hp i).ne (congrArg Subtype.val he)
    have hx : x (p i) = targetPhase i := by
      simp only [x,ite_eq_right hn,inj.extend_apply]
    unfold readPhase
    rw [hq,wrap_pi,hx]
    unfold targetPhase
    rw [← AddCircle.coe_add,sub_add_cancel,wave_coe]
    exact sin_arcsin (abs_le.mp (hv i)).1 (abs_le.mp (hv i)).2
  have hm := mem_closure_image (read_cont q p hq)
    (dense_primeFlow_tail ((a + 2*π)/freq q) x)
  rw [hread] at hm
  apply closure_mono _ hm
  rintro _ ⟨_, ⟨s,hs,rfl⟩,rfl⟩
  refine ⟨reset q s,?_,(funext (reset_read q p hp s)).symm⟩
  have hstart := (div_le_iff₀ (freq_pos q)).mp (mem_Ici.mp hs)
  have hwrap : wrap (primeFlow s q) < 0 + 2*π :=
    (AddCircle.equivIco (2*π) 0 (primeFlow s q)).property.2
  exact ⟨by unfold reset; linarith,reset_zero q s⟩


/-- Delay schedules in one bounded window, of any finite size. -/
theorem turn_schedules (m : ℕ) :
    ∃ t : Fin m → ℝ, (∀ i, t i ∈ window) ∧ Function.Injective t ∧
      ∀ (a : ℝ) (v : Fin m → ℝ), (∀ i, |v i| ≤ 1) →
        v ∈ closure ((fun s i => probe 0 (s + t i)) '' turns a) := by
  let f : ℕ → Nat.Primes := fun k =>
    ⟨Nat.nth Nat.Prime k, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k⟩
  have hm : StrictMono (fun k => (f k).val) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let q := f m
  let p := fun i : Fin m => f i.val
  have hp : ∀ i, (p i).val < q.val := fun i => hm i.isLt
  have inj : Function.Injective p := fun _ _ e =>
    Fin.val_injective (hm.injective (congrArg Subtype.val e))
  refine ⟨fun i => delay q (p i),fun i => (tune (hp i)).1,?_,turn_cube q p hp inj⟩
  intro i j he
  change delay q (p i) = delay q (p j) at he
  have he' : freq (p i) = freq (p j) := by
    rw [← (tune (hp i)).2, ← (tune (hp j)).2, he]
  apply inj
  apply Subtype.ext
  have hi : 0 < ((p i).val : ℝ) := by exact_mod_cast (p i).property.pos
  have hj : 0 < ((p j).val : ℝ) := by exact_mod_cast (p j).property.pos
  exact_mod_cast strictMonoOn_log.injOn hi hj he'

theorem schedules (m : ℕ) (a : ℝ) :
    ∃ t : Fin m → ℝ, (∀ i, t i ∈ window) ∧ Function.Injective t ∧
      ∀ v : Fin m → ℝ, (∀ i, |v i| ≤ 1) →
        v ∈ closure ((fun s i => probe 0 (s + t i)) '' Ici a) := by
  obtain ⟨t,ht,inj,h⟩ := turn_schedules m
  exact ⟨t,ht,inj,fun v hv => closure_mono (image_mono
    (show turns a ⊆ Ici a from fun _ hs => hs.1)) (h a v hv)⟩

/-- For one trajectory, a closed range for each decoder upgrades approximation
to coverage. Compactness suffices for closed range. -/
theorem single_run_dimension (a : ℝ)
    (models : ∀ (m : ℕ) (t : Fin m → ℝ), (∀ i, t i ∈ window) → Function.Injective t →
      ∃ decode : S → Fin m → ℝ, LocallyLipschitz decode ∧ IsClosed (range decode) ∧
        ∀ s ≥ a, ∃ z, ∀ i, decode z i = probe 0 (s + t i)) :
    dimH (univ : Set S) = ⊤ := by
  by_contra h
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt h
  obtain ⟨t,ht,inj,rich⟩ := schedules m a
  obtain ⟨decode,reg,closed,covers⟩ := models m t ht inj
  apply hm.not_ge
  apply samples_le_dim t ht inj decode reg
  have sub : (fun s i => probe 0 (s + t i)) '' Ici a ⊆ range decode := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨z,hz⟩ := covers s hs
    exact ⟨z,funext hz⟩
  intro P
  obtain ⟨z,hz⟩ := closure_minimal sub closed
    (rich (fun i => probe P (t i)) (fun i => (bounded P (t i) 0 0 0).2.2))
  exact ⟨z,congrFun hz⟩

/-- The same exact scalar trace, observed at all sufficiently late starts.
No regularity of the encoding from start time to hidden state is assumed. -/
theorem compact_state_dimension [CompactSpace S] (a : ℝ)
    (state : ℝ → S) (readout : S → ℝ → ℝ)
    (reg : ∀ (m : ℕ) (t : Fin m → ℝ), (∀ i, t i ∈ window) → Function.Injective t →
      LocallyLipschitz (fun z i => readout z (t i)))
    (exact_run : ∀ s ≥ a, ∀ t ∈ window, readout (state s) t = probe 0 (s+t)) :
    dimH (univ : Set S) = ⊤ := by
  apply single_run_dimension a
  intro m t ht inj
  have h := reg m t ht inj
  exact ⟨_,h,(isCompact_range h.continuous).isClosed,fun s hs =>
    ⟨state s,fun i => exact_run s hs _ (ht i)⟩⟩

/-- If the decoder may use unbounded absolute time, a single smooth real input
suffices. The actual curve has dimension at most one before taking closure. -/
theorem unclosed_curve (t : Fin n → ℝ) :
    dimH (range (fun s : ℝ => fun i => probe 0 (s + t i))) ≤ 1 := by
  have h : Differentiable ℝ (fun s : ℝ => fun i => probe 0 (s + t i)) := by
    simp only [one_run]
    apply differentiable_pi.mpr
    intro i
    fun_prop
  simpa using h.dimH_range_le

/-- Dimension jumps at closure for the selected delays, on every tail. -/
theorem closure_dimension (m : ℕ) (a : ℝ) :
    ∃ t : Fin m → ℝ, (∀ i, t i ∈ window) ∧ Function.Injective t ∧
      dimH (closure ((fun s i => probe 0 (s + t i)) '' Ici a)) = m := by
  obtain ⟨t,ht,inj,rich⟩ := schedules m a
  refine ⟨t,ht,inj,le_antisymm ?_ ?_⟩
  · exact (dimH_mono (subset_univ _)).trans_eq (dimH_univ_pi_fin m)
  · rw [← dimH_ball_pi_fin (0 : Fin m → ℝ) zero_lt_one]
    apply dimH_mono
    intro v hv
    rw [Metric.mem_ball,dist_zero_right] at hv
    exact rich v (fun i => by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm v i).trans hv.le)

/-- At any uniform error strictly below one, every sign pattern must occur
in a finite codebook that covers these windows. This needs no regular decoder. -/
theorem bits_required (m : ℕ) (a : ℝ) :
    ∃ t : Fin m → ℝ, (∀ i, t i ∈ window) ∧ Function.Injective t ∧
      ∀ (Z : Type) [Fintype Z] (decode : Z → Fin m → ℝ) (ε : ℝ), ε < 1 →
        (∀ s ≥ a, ∃ z, ∀ i, |decode z i - probe 0 (s + t i)| ≤ ε) →
        2^m ≤ Fintype.card Z := by
  obtain ⟨t,ht,inj,rich⟩ := schedules m a
  refine ⟨t,ht,inj,?_⟩
  intro Z inst decode ε hε cover
  let signs := fun z i => decide (0 < decode z i)
  have surj : Function.Surjective signs := by
    intro b
    let v := fun i => if b i then (1:ℝ) else -1
    have hv : ∀ i, |v i| ≤ 1 := fun i => by unfold v; split <;> norm_num
    obtain ⟨_,⟨s,hs,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (rich v hv)
      (1-ε) (by linarith)
    obtain ⟨z,hz⟩ := cover s hs
    refine ⟨z,funext fun i => ?_⟩
    have hi := lt_of_le_of_lt (dist_le_pi_dist v
      (fun i => probe 0 (s + t i)) i) hd
    rw [Real.dist_eq] at hi
    have h := abs_le.mp (hz i)
    have h' := abs_lt.mp hi
    cases hb : b i
    · simp [v,hb] at h'
      simp [signs,show decode z i ≤ 0 by linarith]
    · simp [v,hb] at h'
      simp [signs,show 0 < decode z i by linarith]
  simpa [Fintype.card_fun] using Fintype.card_le_of_surjective signs surj

/-! ## The compact set of limiting observations, without a model assumption -/

abbrev Archive := (m : ℕ) → Fin m → ℝ

local instance : MetricSpace Archive := PiCountable.metricSpace

/-- Each block projection is 1-Lipschitz on sufficiently small balls in the
countable product metric. The permitted radius depends on the block. -/
theorem block_regular (m : ℕ) : LocallyLipschitz (fun x : Archive => x m) := by
  intro x
  let r := (2 : ℝ)⁻¹ ^ Encodable.encode m
  have hr : 0 < r := by unfold r; positivity
  refine ⟨1,Metric.ball x (r/2),Metric.ball_mem_nhds _ (half_pos hr),?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [Metric.mem_ball] at hy hz
  simp only [NNReal.coe_one,one_mul]
  have hd : dist y z < r := by linarith [dist_triangle_right y z x]
  exact PiCountable.dist_le_dist_pi_of_dist_lt (i := m) hd

/-- All coordinates here are spatial samples taken at the very same instant s. -/
def snapshot (t : (m : ℕ) → Fin m → ℝ) (s : ℝ) : Archive :=
  fun m i => (flow 0 s (-t m i) (t m i * sin (t m i)) 0).2.2

theorem snapshot_compact (t : (m : ℕ) → Fin m → ℝ) (a : ℝ) :
    IsCompact (closure (snapshot t '' turns a)) := by
  have hc : IsCompact (Set.pi univ (fun m => Metric.closedBall (0 : Fin m → ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨s,_,rfl⟩ m _
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (bounded 0 s (-t m i) (t m i * sin (t m i)) 0).2.2

/-- One common start for all blocks. Every member of the closure is approximable
in every finite collection of blocks simultaneously. No product independence
between blocks is needed. -/
theorem infinite_snapshots :
    ∃ t : (m : ℕ) → Fin m → ℝ, (∀ m i, t m i ∈ window) ∧
      (∀ m, Function.Injective (t m)) ∧
      ∀ a : ℝ, IsCompact (closure (snapshot t '' turns a)) ∧
      dimH (closure (snapshot t '' turns a)) = ⊤ := by
  choose t ht inj rich using turn_schedules
  refine ⟨t,ht,inj,fun a => ⟨snapshot_compact t a,?_⟩⟩
  let K := closure (snapshot t '' turns a)
  by_contra h
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt h
  let proj := fun x : Archive => x m
  have reg : LocallyLipschitz proj := block_regular m
  have hc := ((snapshot_compact t a).image reg.continuous).isClosed
  have sub : (fun s i => probe 0 (s + t m i)) '' turns a ⊆ proj '' K := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨snapshot t s,subset_closure (mem_image_of_mem _ hs),
      funext fun i => upstream_sample hs.2 (t m i)⟩
  have ball : Metric.ball (0 : Fin m → ℝ) 1 ⊆ proj '' K := by
    intro v hv
    rw [Metric.mem_ball,dist_zero_right] at hv
    exact closure_minimal sub hc (rich m a v fun i => by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm v i).trans hv.le)
  apply hm.not_ge
  rw [← dimH_ball_pi_fin (0 : Fin m → ℝ) zero_lt_one]
  apply (dimH_mono ball).trans
  apply dimH_image_le_of_locally_lipschitzOn
  intro x _
  obtain ⟨C,U,hU,hL⟩ := reg x
  exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩

/-- A fixed timing resolution eventually fails. Within one bounded delay
window, two arbitrarily close samples can differ by almost the full range. -/
theorem late_gap (a δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ s ≥ a, ∃ d ∈ window, ∃ e ∈ window,
      dist d e < δ ∧ 2 - η < probe 0 (s + d) - probe 0 (s + e) := by
  obtain ⟨C,hC,cover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc (a := π / 2) (b := π)).totallyBounded (δ/2) (half_pos hδ)
  let _ := hC.fintype
  let n := Fintype.card C + 1
  obtain ⟨t,ht,_,rich⟩ := schedules n a
  have pick : ∀ i, ∃ c : C, dist (t i) c.val < δ/2 := by
    intro i
    obtain ⟨c,h⟩ := mem_iUnion.mp (cover (Ioo_subset_Icc_self (ht i)))
    obtain ⟨hc,hb⟩ := mem_iUnion.mp h
    exact ⟨⟨c,hc⟩,Metric.mem_ball.mp hb⟩
  choose f hf using pick
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [n])
  have close : dist (t i) (t j) < δ := by
    have hj := hf j
    rw [← eq] at hj
    linarith [hf i,dist_triangle_right (t i) (t j) (f i).val]
  let v := fun k => if k = i then (1:ℝ) else -1
  have hv : ∀ k, |v k| ≤ 1 := fun k => by unfold v; split <;> norm_num
  obtain ⟨_,⟨s,hs,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (rich v hv) _ (half_pos hη)
  refine ⟨s,hs,t i,ht i,t j,ht j,close,?_⟩
  have h : ∀ k, |v k - probe 0 (s + t k)| < η/2 := fun k => by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (dist_le_pi_dist v (fun k => probe 0 (s + t k)) k) hd
  have hi := (abs_lt.mp (h i)).2
  have hj := (abs_lt.mp (h j)).1
  simp only [v,ite_eq_left rfl,ite_eq_right ne.symm] at hi hj
  linarith

omit [SecondCountableTopology S] in
/-- A compact state with jointly continuous readout on the closed delay
interval is impossible, in any dimension. Compact snapshot closure alone
does not give such a flow. -/
theorem no_joint_decoder [CompactSpace S] (a : ℝ)
    (state : ℝ → S) (readout : S × ℝ → ℝ)
    (reg : ContinuousOn readout (univ ×ˢ Icc (π/2) π)) :
    ¬ (∀ s ≥ a, ∀ t ∈ window, readout (state s,t) = probe 0 (s+t)) := by
  intro h
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_univ.prod isCompact_Icc).uniformContinuousOn_of_continuous reg) 1 zero_lt_one
  obtain ⟨s,hs,d,hd',e,he,hde,hgap⟩ := late_gap a δ 1 hδ zero_lt_one
  have hh := hd (state s,d) ⟨mem_univ _,Ioo_subset_Icc_self hd'⟩
    (state s,e) ⟨mem_univ _,Ioo_subset_Icc_self he⟩ (by
      simpa [Prod.dist_eq,hδ] using hde)
  rw [h s hs d hd',h s hs e he,Real.dist_eq] at hh
  linarith [(abs_lt.mp hh).2]

end
end Unification.EulerProbeDimension

#print axioms Unification.EulerProbeDimension.profile_diff
#print axioms Unification.EulerProbeDimension.profile_periodic
#print axioms Unification.EulerProbeDimension.pinned
#print axioms Unification.EulerProbeDimension.vertical_dx
#print axioms Unification.EulerProbeDimension.vertical_transport
#print axioms Unification.EulerProbeDimension.solves_euler
#print axioms Unification.EulerProbeDimension.periodic
#print axioms Unification.EulerProbeDimension.bounded
#print axioms Unification.EulerProbeDimension.same_initial_vertical
#print axioms Unification.EulerProbeDimension.gradient
#print axioms Unification.EulerProbeDimension.read_target
#print axioms Unification.EulerProbeDimension.prescribe
#print axioms Unification.EulerProbeDimension.samples_le_dim
#print axioms Unification.EulerProbeDimension.upstream_dimension
#print axioms Unification.EulerProbeDimension.one_run
#print axioms Unification.EulerProbeDimension.wrap_pi
#print axioms Unification.EulerProbeDimension.wrap_cont
#print axioms Unification.EulerProbeDimension.wave_coe
#print axioms Unification.EulerProbeDimension.wave_cont
#print axioms Unification.EulerProbeDimension.freq_pos
#print axioms Unification.EulerProbeDimension.tune
#print axioms Unification.EulerProbeDimension.reset_zero
#print axioms Unification.EulerProbeDimension.read_cont
#print axioms Unification.EulerProbeDimension.reset_read
#print axioms Unification.EulerProbeDimension.upstream_sample
#print axioms Unification.EulerProbeDimension.turn_cube
#print axioms Unification.EulerProbeDimension.turn_schedules
#print axioms Unification.EulerProbeDimension.schedules
#print axioms Unification.EulerProbeDimension.single_run_dimension
#print axioms Unification.EulerProbeDimension.compact_state_dimension
#print axioms Unification.EulerProbeDimension.unclosed_curve
#print axioms Unification.EulerProbeDimension.closure_dimension
#print axioms Unification.EulerProbeDimension.bits_required
#print axioms Unification.EulerProbeDimension.block_regular
#print axioms Unification.EulerProbeDimension.snapshot_compact
#print axioms Unification.EulerProbeDimension.infinite_snapshots
#print axioms Unification.EulerProbeDimension.late_gap
#print axioms Unification.EulerProbeDimension.no_joint_decoder

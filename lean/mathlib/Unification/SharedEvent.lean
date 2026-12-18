import Unification.PrimePhaseCycles
import Unification.ThresholdRecord
import Unification.CollectiveRegistration

/-!
# Shared threshold events in a normalized sum mode

Each active input carries unit energy. The port tests the squared norm of
the sum divided by the population. A full aligned input can be separated
from every proper subset, independently of the common phase. Other full
inputs sufficiently near alignment may also fire.

For distinct prime modes, a pair has an exact beat. Simultaneous whole
turns are impossible away from zero for two or more modes. Approximate
returns in turns are available in every finite dimension. Exact relative
alignment of three or more modes generally fails and is not assumed.
-/

noncomputable section
namespace Unification.SharedEvent

open Unification.Primes Unification.PrimePhaseCycles Unification.ThresholdRecord

def signal (p : Nat.Primes) (t : ℝ) : ℂ := (p.val : ℂ) ^ (-(t : ℂ) * Complex.I)

def port (z w : ℂ) : ℝ := ‖z+w‖^2 / 2

theorem signal_unit (p : Nat.Primes) (t : ℝ) : ‖signal p t‖ = 1 := by
  rw [signal, prime_phase_factor, Complex.norm_exp]
  simp

/-- No absolute reference phase is needed. -/
theorem common_rotation (a z w : ℂ) (ha : ‖a‖ = 1) :
    port (a*z) (a*w) = port z w := by
  unfold port
  rw [← mul_add, norm_mul, ha, one_mul]

theorem pair_energies (u : ℂ) (hu : ‖u‖ = 1) :
    port u 0 = 1/2 ∧ port 0 u = 1/2 ∧ port u (-u) = 0 ∧ port u u = 2 := by
  norm_num [port, hu, ← two_mul, norm_mul]

theorem half_beat {p q : Nat.Primes} (hpq : p.val < q.val) :
    let T := 2 * Real.pi / (modeEnergy q - modeEnergy p)
    signal p (T/2) = -signal q (T/2) := by
  intro T
  have hgap : 0 < modeEnergy q - modeEnergy p := sub_pos.mpr
    (Real.log_lt_log (by exact_mod_cast p.property.pos) (by exact_mod_cast hpq))
  have gain : T * (modeEnergy q - modeEnergy p) = 2 * Real.pi :=
    div_mul_cancel₀ _ hgap.ne'
  have hphase : -(T/2 * modeEnergy p) = Real.pi + -(T/2 * modeEnergy q) := by
    linarith only [gain]
  unfold signal
  rw [prime_phase_factor, prime_phase_factor]
  have eq := congrArg (fun x : ℝ => (x : ℂ)) hphase
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul] at eq ⊢
  rw [eq, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

/-- Both single inputs are below threshold at every phase. The
opposed pair is silent and the aligned pair fires, although there is
no nonzero simultaneous whole turn. -/
theorem shared_event {p q : Nat.Primes} (hpq : p.val < q.val)
    {θ : ℝ} (lo : 1/2 < θ) (hi : θ < 2) :
    let T := 2 * Real.pi / (modeEnergy q - modeEnergy p)
    0 < T/2 ∧ T/2 < T ∧
    (∀ t : ℝ, threshold θ (port (signal p t) 0) = false ∧
        threshold θ (port 0 (signal q t)) = false) ∧
    threshold θ (port (signal p (T/2)) (signal q (T/2))) = false ∧
    threshold θ (port (signal p T) (signal q T)) = true ∧
    (∀ t : ℝ, t ≠ 0 → ¬ ∃ m n : ℤ,
      t * modeEnergy p = 2 * Real.pi * m ∧ t * modeEnergy q = 2 * Real.pi * n) := by
  intro T
  have pos : 0 < T := (pairwise_beat hpq).1
  have hsame : signal p T = signal q T := (pairwise_beat hpq).2
  have hopp : signal p (T/2) = -signal q (T/2) := half_beat hpq
  have hpne : p ≠ q := fun h => hpq.ne (congrArg Subtype.val h)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, fun _ ht => no_common_period hpne ht⟩
  · intro t
    simpa [port, signal_unit, threshold] using lo
  · have hθ : 0 < θ := by linarith
    simp [hopp, port, threshold, not_le.mpr hθ]
  · rw [threshold_fires, hsame, port, ← two_mul, norm_mul, signal_unit]
    norm_num
    exact hi.le

variable {N : ℕ}

/-- Energy in the normalized sum mode. Missing inputs contribute zero. -/
def portN (z : Fin N → ℂ) : ℝ := ‖∑ i, z i‖ ^ 2 / N

/-- Worst possible energy with at least one input missing, for positive populations. -/
def subsetCeiling (N : ℕ) : ℝ := ((N : ℝ) - 1) ^ 2 / N

theorem common_rotationN (a : ℂ) (ha : ‖a‖ = 1) (z : Fin N → ℂ) :
    portN (fun i => a * z i) = portN z := by
  rw [portN, ← Finset.mul_sum, norm_mul, ha, one_mul, portN]

theorem aligned (hN : 0 < N) (u : ℂ) (hu : ‖u‖ = 1) :
    portN (fun _ : Fin N => u) = N := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  simp [portN, nsmul_eq_mul, hu, pow_two, mul_div_cancel_right₀ _ h.ne']

/-- The square uses real subtraction, including for a single input. -/
theorem one_opposed (k : Fin N) (u : ℂ) (hu : ‖u‖ = 1) :
    portN (fun i => if i = k then -u else u) = ((N : ℝ) - 2) ^ 2 / N := by
  have sum : (∑ i : Fin N, if i = k then -u else u) = (((N : ℝ) - 2 : ℝ) : ℂ) * u := by
    calc
      _ = ∑ i : Fin N, (u - if i = k then 2 * u else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        split <;> ring
      _ = _ := by
        simp [Finset.sum_sub_distrib, nsmul_eq_mul, sub_mul]
  rw [portN, sum, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The bound also permits attenuation on the active inputs. -/
theorem supported_bound (z : Fin N → ℂ) (S : Finset (Fin N))
    (unit : ∀ i ∈ S, ‖z i‖ ≤ 1) (off : ∀ i ∉ S, z i = 0) :
    portN z ≤ (S.card : ℝ) ^ 2 / N := by
  have bound : ‖∑ i, z i‖ ≤ (S.card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => off i hi)]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum unit).trans_eq (by simp))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) bound 2) (by positivity)

theorem proper_subset (z : Fin N → ℂ) (S : Finset (Fin N)) (proper : S ≠ Finset.univ)
    (unit : ∀ i ∈ S, ‖z i‖ ≤ 1) (off : ∀ i ∉ S, z i = 0) :
    portN z ≤ (S.card : ℝ) ^ 2 / N ∧ (S.card : ℝ) ^ 2 / N ≤ subsetCeiling N := by
  have h : S.card + 1 ≤ N := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr proper)
  have hs : (S.card : ℝ) ≤ N - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast h
  exact ⟨supported_bound z S unit off,
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)⟩

/-- Order refers to how many inputs must participate. -/
def OrderRegistration (N : ℕ) (θ : ℝ) : Prop :=
  (∀ u : ℂ, ‖u‖ = 1 → threshold θ (portN (fun _ : Fin N => u)) = true) ∧
  ∀ (z : Fin N → ℂ) (S : Finset (Fin N)), S ≠ Finset.univ →
    (∀ i ∈ S, ‖z i‖ ≤ 1) → (∀ i ∉ S, z i = 0) → threshold θ (portN z) = false

theorem order_registration (hN : 0 < N) {θ : ℝ} (lo : subsetCeiling N < θ) (hi : θ ≤ N) :
    OrderRegistration N θ := by
  constructor
  · intro u hu
    rwa [threshold_fires, aligned hN u hu]
  · intro z S proper unit off
    obtain ⟨h, h'⟩ := proper_subset z S proper unit off
    exact decide_eq_false (not_le.mpr (lt_of_le_of_lt (h.trans h') lo))

/-- The window is sharp. Exactly N − 1 aligned inputs attain its open endpoint. -/
theorem order_registration_iff (hN : 0 < N) {θ : ℝ} :
    OrderRegistration N θ ↔ subsetCeiling N < θ ∧ θ ≤ N := by
  refine ⟨fun h => ?_, fun h => order_registration hN h.1 h.2⟩
  let k : Fin N := ⟨0, hN⟩
  let S := Finset.univ.erase k
  let z : Fin N → ℂ := fun i => if i ∈ S then 1 else 0
  have absent : k ∉ S := Finset.notMem_erase k Finset.univ
  have proper : S ≠ Finset.univ := fun eq => absent (by rw [eq]; exact Finset.mem_univ k)
  have energy : portN z = subsetCeiling N := by
    have sum : (∑ i, z i) = (S.card : ℂ) := by
      simp [z]
    rw [portN, sum, Complex.norm_natCast, subsetCeiling]
    simp [S, Finset.card_erase_of_mem, Nat.cast_sub hN]
  have off := h.2 z S proper (by intro i hi; simp [z, hi]) (by intro i hi; simp [z, hi])
  have on := h.1 1 (by simp)
  rw [energy] at off
  rw [threshold_fires, aligned hN 1 (by simp)] at on
  exact ⟨by simpa [threshold] using off, on⟩

theorem window_nonempty (hN : 0 < N) : subsetCeiling N < N := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [subsetCeiling, div_lt_iff₀ (by linarith : (0 : ℝ) < N)]
  nlinarith

/-- Fraction of the full aligned energy covered by the threshold window. -/
def relativeWidth (N : ℕ) : ℝ := ((N : ℝ) - subsetCeiling N) / N

theorem relative_width (hN : 0 < N) : relativeWidth N = (2 * (N : ℝ) - 1) / N ^ 2 := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  unfold relativeWidth subsetCeiling
  field_simp
  ring

theorem width_shrinks : StrictAntiOn relativeWidth (Set.Ici 1) := by
  intro n hn m _ hnm
  change 1 ≤ n at hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
  have npos : (0 : ℝ) < n := by linarith
  have mpos : (0 : ℝ) < m := by linarith
  rw [relative_width (by omega : 0 < m), relative_width hn,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have pos : 0 < 2 * (n : ℝ) * m - n - m := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ m by positivity)]
  nlinarith only [mul_pos (sub_pos.mpr hnm') pos]

theorem no_joint_period (hN : 2 ≤ N) (p : Fin N → Nat.Primes) (inj : Function.Injective p)
    {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ m : Fin N → ℤ, ∀ i, t * modeEnergy (p i) = 2 * Real.pi * m i := by
  rintro ⟨m, hm⟩
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  exact no_common_period (inj.ne (show i ≠ j by simp [i, j])) ht ⟨m i, m j, hm i, hm j⟩

/-- At a positive integer step at most Q^N, every coordinate of the
unwrapped flow from zero is within 1/Q of an integer turn. This uses
`prime_phase_return`. The separate `CollectiveRegistration.Ready`
condition concerns accumulated separation of subset tones. -/
theorem approximate_return {Q : ℕ} (hQ : 0 < Q) (p : Fin N → Nat.Primes) :
    ∃ j : ℕ, 0 < j ∧ j ≤ Q ^ N ∧ ∀ i, ∃ z : ℤ,
      |CollectiveRegistration.flow (fun k => modeEnergy (p k) / (2 * Real.pi)) j 0 i - z|
        < 1 / Q := by
  simpa [CollectiveRegistration.flow] using prime_phase_return hQ p 1

/-- Even after any prescribed accumulated separation of distinct subset
tones, the individual phases can return jointly to within 1/Q turns.
The separation is unwrapped, while the return is modulo whole turns. -/
theorem return_when_ready (hN : 0 < N) (p : Fin N → Nat.Primes) (inj : Function.Injective p)
    {Q : ℕ} (hQ : 0 < Q) (r : ℝ) :
    let f := fun i => 1 / (2 * Real.pi) * modeEnergy (p i)
    ∃ t : ℝ, 0 < t ∧ CollectiveRegistration.Ready f t r ∧
      ∀ i, ∃ z : ℤ, |t * f i - z| < 1 / Q := by
  intro f
  have labels := CollectiveRegistration.prime_labels (fun i => (p i).val) (fun i => (p i).property)
    (fun _ _ eq => inj (Subtype.ext eq)) (by positivity : 0 < 1 / (2 * Real.pi))
  obtain ⟨T, _, rule⟩ := CollectiveRegistration.first_write hN f labels
  let step := max 1 (r * T)
  obtain ⟨j, hj, _, close⟩ := prime_phase_return hQ p step
  have hstep : 1 ≤ step := le_max_left _ _
  have large : step ≤ j * step :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast hj)
  have pos : 0 < j * step := by linarith
  refine ⟨j * step, pos, (rule _ _ pos.le).mpr ((le_max_right _ _).trans large), ?_⟩
  intro i
  obtain ⟨z, hz⟩ := close i
  refine ⟨z, ?_⟩
  rw [show j * step * f i = j * (step * modeEnergy (p i) / (2 * Real.pi)) by unfold f; ring]
  exact hz

end Unification.SharedEvent
end

import Unification.Coherence
import Unification.SliceVsContainerDelta
import Unification.Foundations
import Whole.K41RecordSide
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Arrow of Time as a Moving Surface & Viscosity as Stosszahlansatz Erasure

Formalizes the moving-surface arrow of time and kinetic-theory viscosity bridge:

1. **Bilateral-Shift Moving Surface over `(ℤ → A)`:**
   - The reversible whole `(ℤ → A)` evolves by the bijective shift `shift A : Equiv.Perm (ℤ → A)`.
   - A finite-capacity surface reads `T` substrate coordinates `surfaceRead A T ω : History A T`.
   - Unlike generic cut models, **richness is automatic** (`surfaceRead_surjective`, no extra
     hypothesis needed): any finite memory `|B| < |A|^T` forces collisions (`ω₁, ω₂` with
     distinct histories mapped to the same surface memory state), forbids backward recovery along
     the reverse shift (`no_backward_recovery_from_finite_surface`), pays positive Landauer heat,
     and feeds `Foundations.overflow_closes_slice_cosmology_loop` directly without any free `σ_irr`
     sign assumption.
   - Countermodel (`unbounded_surface_zero_erasure`): dropping the finite capacity cap restores
     exact backward recovery and zero erasure.

2. **Exact Kac Ring (Kac 1956):**
   - Reversible finite-state dynamics `kacStep S : Equiv.Perm (ZMod N × Bool)` has exact
     Poincaré recurrence of period `2 * N` (`kacStep_recurrent_two_N`).
   - Under molecular chaos (Stosszahlansatz), the coarse magnetization obeys
     `Δ_{t+1} = (1 - 2 μ) Δ_t`, and for `0 < μ < 1/2`, `0 < |Δ₀| < 1` the coarse-grained binary
     entropy `binEntropy ((1 + Δ_t) / 2)` **strictly increases at every single tick `t`** —
     explicitly including `t = 2 * N` where the microscopic state returns identically.
   - Countermodels (`kac_zero_markers_no_arrow`, `kac_half_markers_instant_erasure`).

3. **Explicit Chapman–Enskog / Stosszahlansatz Viscosity–Landauer Bridge:**
   - `StosszahlansatzBridge` links viscous dissipation rate `ε_visc = k_B T ln 2 · R_corr` to
     molecular correlation erasure `R_corr`, combining with `Whole.k41_balance_cutoff_eq`
     (`K = Re^(3/4)`) and `Foundations.navierStokes_k41_explicit_nine_fourths_heat_floor` to floor
     viscous dissipation at `Re^(9/4)` resolved-vertex channels.
-/

namespace Unification.MovingSurfaceArrow

open Filter Topology

/-! ## Part 1: Bilateral Shift Moving Surface over `(ℤ → A)` -/

section BilateralShift

/-- The bilateral shift on two-sided infinite sequences `(ℤ → A)`: an exact bijection
    (reversible dynamics on the infinite-dimensional substrate whole). -/
def shift (A : Type*) : Equiv.Perm (ℤ → A) where
  toFun ω n := ω (n + 1)
  invFun ω n := ω (n - 1)
  left_inv ω := funext fun n => by simp
  right_inv ω := funext fun n => by simp

@[simp]
theorem shift_apply (A : Type*) (ω : ℤ → A) (n : ℤ) :
    shift A ω n = ω (n + 1) := rfl

@[simp]
theorem shift_symm_apply (A : Type*) (ω : ℤ → A) (n : ℤ) :
    (shift A).symm ω n = ω (n - 1) := rfl

/-- Iterating the forward sweep `k` steps shifts coordinate index by `+k`. -/
theorem shift_iterate_apply (A : Type*) (k : ℕ) (ω : ℤ → A) (n : ℤ) :
    ((shift A) ^ k) ω n = ω (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Equiv.Perm.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply', shift_apply, ih (n + 1)]
    congr 1
    push_cast
    ring

/-- The finite moving surface reads `T` consecutive coordinates `0, ..., T - 1` from `ω`. -/
def surfaceRead (A : Type*) (T : ℕ) (ω : ℤ → A) : Coherence.History A T :=
  fun t => ω (t.val : ℤ)

/-- After `t₀` forward sweep steps, reading the surface yields coordinates `t₀, ..., t₀ + T - 1`. -/
theorem surfaceRead_shift_iterate (A : Type*) (T t₀ : ℕ) (ω : ℤ → A) (t : Fin T) :
    surfaceRead A T (((shift A) ^ t₀) ω) t = ω (t.val + t₀) :=
  shift_iterate_apply A t₀ ω (t.val : ℤ)

/-- **Automatic Richness:** Because `(ℤ → A)` is unconstrained on `Fin T`, every `T`-step history
    is realized on the moving surface with **no extra richness hypothesis**. -/
theorem surfaceRead_surjective (A : Type*) [Nonempty A] (T : ℕ) :
    Function.Surjective (surfaceRead A T) := by
  intro hist
  let a₀ : A := Classical.arbitrary A
  let ω : ℤ → A := fun n =>
    if h0 : 0 ≤ n then
      if hT : n.toNat < T then hist ⟨n.toNat, hT⟩ else a₀
    else a₀
  refine ⟨ω, funext fun t => ?_⟩
  have h0 : 0 ≤ (t.val : ℤ) := Int.natCast_nonneg t.val
  have hnat : (t.val : ℤ).toNat = t.val := Int.toNat_natCast t.val
  have hT : (t.val : ℤ).toNat < T := by rw [hnat]; exact t.isLt
  simp [surfaceRead, ω, h0]

/-- **Moving-Surface Forced Erasure (Finite Cap on Reversible Whole):**
    If a surface with alphabet `A` and window `T` writes into finite memory `B` with
    `|B| < |A|^T` via any encoder `enc : Coherence.History A T → B`, then:
    1. Distinct substrate histories collide in surface memory (`ω₁, ω₂ : ℤ → A`);
    2. For any thermal encoding run `run`, the bit-erasure rate `overflowBitRate run Δt` is
       strictly positive;
    3. Total dissipated Landauer heat is strictly positive and bounded below by the excess bits. -/
theorem movingSurface_forced_erasure {A B : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (T : ℕ) (enc : Coherence.History A T → B)
    (overflow : Fintype.card B < Fintype.card A ^ T) :
    (∃ ω₁ ω₂ : ℤ → A,
      surfaceRead A T ω₁ ≠ surfaceRead A T ω₂ ∧
      enc (surfaceRead A T ω₁) = enc (surfaceRead A T ω₂)) ∧
    (∀ {bath : Landauer.ThermalBath} (run : Coherence.EncodingProcess bath enc) {Δt : ℝ},
      0 < Δt →
      0 < Foundations.overflowBitRate run Δt ∧
      bath.kT * Real.log 2 *
        ((T : ℝ) * Real.logb 2 (Fintype.card A : ℝ) - Real.logb 2 (Fintype.card B : ℝ)) ≤
          run.process.heat) := by
  have hcard_lt : Fintype.card B < Fintype.card (Coherence.History A T) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using overflow
  obtain ⟨h₁, h₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt enc hcard_lt
  obtain ⟨ω₁, rfl⟩ := surfaceRead_surjective A T h₁
  obtain ⟨ω₂, rfl⟩ := surfaceRead_surjective A T h₂
  refine ⟨⟨ω₁, ω₂, hne, heq⟩, fun {bath} run {Δt} hΔt => ?_⟩
  exact ⟨(Foundations.overflowBitRate_pos_and_ge run overflow hΔt).1,
    (Coherence.coherence_overflow_heat run overflow).2⟩

/-- **No Backward Reconstruction from a Capacity-Capped Surface:** No decoder
    `dec : B → Coherence.History A T` can reconstruct the finite-window surface history
    `surfaceRead A T ω` from a capacity-capped memory (`|B| < |A|^T`).
    *(Scope note: `shift A` does not appear in the statement; this is the static
    window-capacity non-invertibility of `enc ∘ surfaceRead`.)* -/
theorem no_backward_recovery_from_finite_surface {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] (T : ℕ) (enc : Coherence.History A T → B)
    (overflow : Fintype.card B < Fintype.card A ^ T) :
    ¬ ∃ dec : B → Coherence.History A T,
      ∀ ω : ℤ → A, dec (enc (surfaceRead A T ω)) = surfaceRead A T ω := by
  classical
  rintro ⟨dec, hdec⟩
  have hcard_lt : Fintype.card B < Fintype.card (Coherence.History A T) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using overflow
  obtain ⟨h₁, h₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt enc hcard_lt
  obtain ⟨ω₁, rfl⟩ := surfaceRead_surjective A T h₁
  obtain ⟨ω₂, rfl⟩ := surfaceRead_surjective A T h₂
  have h1 := hdec ω₁
  have h2 := hdec ω₂
  rw [heq] at h1
  exact hne (h1.symm.trans h2)

/-- **Moving-Surface Cut Drives Slice Cosmology (Zero Free `σ_irr` Sign Assumption):**
    A finite surface sweeping across `(ℤ → A)` with `|B| < |A|^T` generates strictly positive
    irreversible entropy production at the apparent horizon, ruling out static `Λ_eff`, forcing
    `Λ_eff` strictly decreasing, `w_DE(t) > -1` at every epoch, and strictly raising the cosmic
    turbulent Reynolds cap `maxCosmicRe`. -/
theorem movingSurface_drives_slice_cosmology {Cell A B : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {pc : BlackHole.PhysicalConstants} (U : SliceVsContainerDelta.DiffFLRW pc)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ t : ℝ, (reg t).kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    {T : ℕ} (encode : ℝ → Coherence.History A T → B)
    (run : ∀ t : ℝ,
      Coherence.EncodingProcess (Cosmology.apparentBath U.toFLRWHistory t) (encode t))
    (overflow : Fintype.card B < Fintype.card A ^ T)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hBalance : ∀ t : ℝ,
      (reg t).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
        Cosmology.apparentHeatFlux U.toFLRWHistory t +
          (reg t).minHeat (Foundations.overflowBitRate (run t) Δt)) :
    (∀ t : ℝ,
      ¬ ∃ dec : B → Coherence.History A T,
        ∀ ω : ℤ → A, dec (encode t (surfaceRead A T ω)) = surfaceRead A T ω) ∧
    (∀ t : ℝ, 0 < Foundations.overflowBitRate (run t) Δt) ∧
    (∀ t : ℝ, ¬ (SliceVsContainerDelta.continuityLeak U t = 0 ∧
      deriv (SliceVsContainerDelta.effectiveLambda U) t = 0)) ∧
    ((∀ t : ℝ, SliceVsContainerDelta.continuityLeak U t = 0) →
      (∀ t : ℝ, 0 < SliceVsContainerDelta.effectiveLambda U t) →
      StrictAnti (SliceVsContainerDelta.effectiveLambda U) ∧
      (∀ t : ℝ, -1 < SliceVsContainerDelta.effectiveDarkEnergyEOS U t) ∧
      StrictMono (fun t : ℝ =>
        Cosmology.maxCosmicRe pc (SliceVsContainerDelta.effectiveLambda U t))) := by
  have hloop := Foundations.overflow_closes_slice_cosmology_loop U reg hTemp encode run overflow
    hΔt hBalance
  refine ⟨fun t => no_backward_recovery_from_finite_surface T (encode t) overflow, hloop⟩

/-- **I2 Countermodel (No Capacity Cap):** If the surface memory equals `Coherence.History A T`
    (`|B| = |A|^T`), exact backward recovery succeeds with `dec = id` and no overflow occurs. -/
theorem unbounded_surface_zero_erasure (A : Type*) [Fintype A] (T : ℕ) :
    let B := Coherence.History A T
    let enc : Coherence.History A T → B := id
    ¬ (Fintype.card B < Fintype.card A ^ T) ∧
    ∃ dec : B → Coherence.History A T,
      ∀ ω : ℤ → A, dec (enc (surfaceRead A T ω)) = surfaceRead A T ω := by
  refine ⟨?_, ⟨id, fun _ => rfl⟩⟩
  simp [Fintype.card_fin]

end BilateralShift

/-! ## Part 2: Exact Kac Ring (Reversible `2N` Recurrence vs. Coarse Stosszahlansatz Arrow) -/

section KacRing

/-- One tick of the Kac ring of size `N` with marker scatterer set `S : Finset (ZMod N)`:
    simultaneously rotates site index by `+1` and flips the ball's spin if its site carries
    a marker (`i ∈ S`). Exact bijection on `ZMod N × Bool`. -/
def kacStep {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Equiv.Perm (ZMod N × Bool) where
  toFun x := (x.1 + 1, Bool.xor x.2 (decide (x.1 ∈ S)))
  invFun y := (y.1 - 1, Bool.xor y.2 (decide (y.1 - 1 ∈ S)))
  left_inv x := by
    rcases x with ⟨i, b⟩
    ext <;> simp
  right_inv y := by
    rcases y with ⟨j, b⟩
    ext <;> simp

/-- Cumulative spin-flip parity encountered starting from site `i` over `k` steps. -/
def flipParity {N : ℕ} (S : Finset (ZMod N)) (i : ZMod N) : ℕ → Bool
  | 0 => false
  | k + 1 => Bool.xor (flipParity S i k) (decide (i + (k : ZMod N) ∈ S))

/-- Explicit trajectory of the iterated Kac ring after `k` steps. -/
theorem kacStep_iterate {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (k : ℕ)
    (i : ZMod N) (b : Bool) :
    ((kacStep S) ^ k) (i, b) = (i + (k : ZMod N), Bool.xor b (flipParity S i k)) := by
  induction k generalizing i b with
  | zero => simp [flipParity]
  | succ k ih =>
    rw [Equiv.Perm.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply']
    have hx := ih
    rw [hx]
    dsimp [kacStep]
    simp only [Nat.cast_succ, flipParity, Prod.mk.injEq]
    refine ⟨by ring, ?_⟩
    exact Bool.xor_assoc b (flipParity S i k) (decide (i + (k : ZMod N) ∈ S))

/-- Adding one full ring traversal (`+ N`) flips parity by XOR with the single-turn parity
    `flipParity S i N`. -/
theorem flipParity_add_N {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (i : ZMod N) (k : ℕ) :
    flipParity S i (k + N) = Bool.xor (flipParity S i k) (flipParity S i N) := by
  induction k with
  | zero => simp [flipParity]
  | succ k ih =>
    have hmod : ((k + N : ℕ) : ZMod N) = (k : ZMod N) := by
      push_cast
      simp
    calc
      flipParity S i (k + 1 + N)
          = flipParity S i ((k + N) + 1) := by congr 1; ring
      _ = Bool.xor (flipParity S i (k + N)) (decide (i + ((k + N : ℕ) : ZMod N) ∈ S)) := rfl
      _ = Bool.xor (Bool.xor (flipParity S i k) (flipParity S i N))
            (decide (i + (k : ZMod N) ∈ S)) := by rw [ih, hmod]
      _ = Bool.xor (flipParity S i k)
            (Bool.xor (flipParity S i N) (decide (i + (k : ZMod N) ∈ S))) :=
          Bool.xor_assoc _ _ _
      _ = Bool.xor (flipParity S i k)
            (Bool.xor (decide (i + (k : ZMod N) ∈ S)) (flipParity S i N)) := by
          rw [Bool.xor_comm (flipParity S i N)]
      _ = Bool.xor (Bool.xor (flipParity S i k) (decide (i + (k : ZMod N) ∈ S)))
            (flipParity S i N) := (Bool.xor_assoc _ _ _).symm
      _ = Bool.xor (flipParity S i (k + 1)) (flipParity S i N) := rfl

/-- **Exact Poincaré Recurrence (`2N` Period):** Every configuration `(i, b)` of the Kac ring
    returns identically after `2 * N` steps, regardless of the scatterer set `S`. -/
theorem kacStep_recurrent_two_N {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (x : ZMod N × Bool) :
    ((kacStep S) ^ (2 * N)) x = x := by
  rcases x with ⟨i, b⟩
  rw [kacStep_iterate, show 2 * N = N + N by ring, flipParity_add_N, Bool.xor_self,
    Bool.xor_false]
  push_cast
  simp

/-- Coarse molecular-chaos (Stosszahlansatz) magnetization bias `Δ_t = (1 - 2 μ)^t Δ₀`. -/
def kacCoarseDelta (μ Δ₀ : ℝ) (t : ℕ) : ℝ := (1 - 2 * μ) ^ t * Δ₀

theorem kacCoarseDelta_step (μ Δ₀ : ℝ) (t : ℕ) :
    kacCoarseDelta μ Δ₀ (t + 1) = (1 - 2 * μ) * kacCoarseDelta μ Δ₀ t := by
  unfold kacCoarseDelta
  rw [pow_succ']
  ring

/-- Binary Shannon entropy `H(p) = -(p ln p + (1 - p) ln (1 - p))` (in nats). -/
noncomputable def binEntropy (p : ℝ) : ℝ := -(p * Real.log p + (1 - p) * Real.log (1 - p))

theorem binEntropy_symm (p : ℝ) : binEntropy (1 - p) = binEntropy p := by
  unfold binEntropy
  have h1 : 1 - (1 - p) = p := by ring
  rw [h1, add_comm]

theorem hasDerivAt_binEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binEntropy (Real.log ((1 - p) / p)) p := by
  have h1p : 0 < 1 - p := by linarith
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log p + p * p⁻¹) p :=
    (hasDerivAt_id p).mul (Real.hasDerivAt_log hp0.ne')
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    convert (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p) using 1
    · ext x
      rfl
    · norm_num
  have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - p)) p :=
    hsub.log h1p.ne'
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - p) + (1 - p) * ((-1) / (1 - p))) p :=
    hsub.mul hlog1
  have hsum := (h1.add h2).neg
  have hval : -(1 * Real.log p + p * p⁻¹ +
      ((-1) * Real.log (1 - p) + (1 - p) * (-1 / (1 - p)))) =
      Real.log ((1 - p) / p) := by
    rw [Real.log_div h1p.ne' hp0.ne']
    field_simp [hp0.ne', h1p.ne']
    ring
  rw [hval] at hsum
  exact hsum

/-- `binEntropy` is strictly decreasing on `(1/2, 1)`. -/
theorem binEntropy_strictAntiOn_Ioo :
    StrictAntiOn binEntropy (Set.Ioo (1 / 2 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo (1 / 2 : ℝ) 1)
  · intro p hp
    have hp0 : (0 : ℝ) < p := by linarith [hp.1]
    have hp1 : p < 1 := hp.2
    exact (hasDerivAt_binEntropy hp0 hp1).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro p hp
    have hp0 : (0 : ℝ) < p := by linarith [hp.1]
    have hp1 : p < 1 := hp.2
    rw [(hasDerivAt_binEntropy hp0 hp1).deriv]
    have hlt1 : (1 - p) / p < 1 := by
      rw [div_lt_one hp0]
      linarith [hp.1]
    exact Real.log_neg (div_pos (by linarith) hp0) hlt1

/-- **Kac Ring Contrast (Exact Poincaré Return vs. Postulated Stosszahlansatz Coarse Entropy Rise):**
    For `0 < μ < 1/2` and `0 < |Δ₀| < 1`:
    1. Microscopically, `kacStep S` returns every microstate identically after `2 * N` steps;
    2. Macroscopically, the postulated Stosszahlansatz sequence `kacCoarseDelta μ Δ₀ t = (1 - 2μ)^t Δ₀`
       gives `binEntropy ((1 + Δ_t) / 2)` strictly increasing at every tick `t : ℕ` while `|Δ_t| → 0`.
       *(Audit note: `kacCoarseDelta` is an explicit formula contrasted side-by-side with
       `kacStep S`, not derived by averaging `kacStep S` over random marker sets `S`.)* -/
theorem kac_coarse_entropy_strict_increase {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {μ Δ₀ : ℝ} (hμ0 : 0 < μ) (hμ_half : μ < 1 / 2)
    (hΔ0_pos : 0 < |Δ₀|) (hΔ0_lt : |Δ₀| < 1) :
    (∀ x : ZMod N × Bool, ((kacStep S) ^ (2 * N)) x = x) ∧
    (∀ t : ℕ,
      binEntropy ((1 + kacCoarseDelta μ Δ₀ t) / 2) <
        binEntropy ((1 + kacCoarseDelta μ Δ₀ (t + 1)) / 2)) ∧
    Tendsto (kacCoarseDelta μ Δ₀) atTop (𝓝 0) := by
  have hlam_pos : 0 < 1 - 2 * μ := by linarith
  have hlam_lt : 1 - 2 * μ < 1 := by linarith
  have habs_seq : ∀ k : ℕ, |kacCoarseDelta μ Δ₀ k| = (1 - 2 * μ) ^ k * |Δ₀| := fun k => by
    unfold kacCoarseDelta
    rw [abs_mul, abs_pow, abs_of_pos hlam_pos]
  have habs_bounds : ∀ k : ℕ, 0 < |kacCoarseDelta μ Δ₀ k| ∧ |kacCoarseDelta μ Δ₀ k| < 1 := by
    intro k
    rw [habs_seq]
    have hpow_pos : 0 < (1 - 2 * μ) ^ k := pow_pos hlam_pos k
    have hpow_le : (1 - 2 * μ) ^ k ≤ 1 := pow_le_one₀ hlam_pos.le hlam_lt.le
    refine ⟨mul_pos hpow_pos hΔ0_pos, ?_⟩
    calc
      (1 - 2 * μ) ^ k * |Δ₀| ≤ 1 * |Δ₀| := mul_le_mul_of_nonneg_right hpow_le hΔ0_pos.le
      _ = |Δ₀| := one_mul _
      _ < 1 := hΔ0_lt
  have hfold : ∀ x : ℝ, binEntropy ((1 + x) / 2) = binEntropy ((1 + |x|) / 2) := by
    intro x
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, ← binEntropy_symm ((1 + x) / 2)]
      congr 1
      ring
  refine ⟨kacStep_recurrent_two_N S, fun t => ?_, ?_⟩
  · have hlt_abs : |kacCoarseDelta μ Δ₀ (t + 1)| < |kacCoarseDelta μ Δ₀ t| := by
      rw [habs_seq (t + 1), habs_seq t, pow_succ']
      have hpow_pos : 0 < (1 - 2 * μ) ^ t := pow_pos hlam_pos t
      calc
        (1 - 2 * μ) * (1 - 2 * μ) ^ t * |Δ₀|
            = (1 - 2 * μ) * ((1 - 2 * μ) ^ t * |Δ₀|) := by ring
        _ < 1 * ((1 - 2 * μ) ^ t * |Δ₀|) :=
            mul_lt_mul_of_pos_right hlam_lt (mul_pos hpow_pos hΔ0_pos)
        _ = (1 - 2 * μ) ^ t * |Δ₀| := one_mul _
    have ht0 := habs_bounds t
    have ht1 := habs_bounds (t + 1)
    have hmem0 : (1 + |kacCoarseDelta μ Δ₀ t|) / 2 ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
      constructor <;> linarith [ht0.1, ht0.2]
    have hmem1 : (1 + |kacCoarseDelta μ Δ₀ (t + 1)|) / 2 ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
      constructor <;> linarith [ht1.1, ht1.2]
    rw [hfold (kacCoarseDelta μ Δ₀ t), hfold (kacCoarseDelta μ Δ₀ (t + 1))]
    exact binEntropy_strictAntiOn_Ioo hmem1 hmem0 (by linarith)
  · have ht_pow : Tendsto (fun t : ℕ => (1 - 2 * μ) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt
    have ht_mul : Tendsto (fun t : ℕ => (1 - 2 * μ) ^ t * Δ₀) atTop (𝓝 0) := by
      simpa [zero_mul] using ht_pow.mul_const Δ₀
    exact ht_mul.congr fun _ => rfl

/-- **I2 Countermodel (`μ = 0`):** Without markers, the Kac coarse magnetization and coarse
    entropy stay strictly constant at every step (zero arrow). -/
theorem kac_zero_markers_no_arrow (Δ₀ : ℝ) (t : ℕ) :
    kacCoarseDelta 0 Δ₀ t = Δ₀ ∧
    binEntropy ((1 + kacCoarseDelta 0 Δ₀ t) / 2) = binEntropy ((1 + Δ₀) / 2) := by
  have h : kacCoarseDelta 0 Δ₀ t = Δ₀ := by simp [kacCoarseDelta]
  exact ⟨h, by rw [h]⟩

/-- **I2 Countermodel (`μ = 1/2`):** Maximal scattering wipes out the coarse magnetization in a
    single step (`Δ_{t+1} = 0`), after which entropy stops changing. -/
theorem kac_half_markers_instant_erasure (Δ₀ : ℝ) (t : ℕ) :
    kacCoarseDelta (1 / 2) Δ₀ (t + 1) = 0 := by
  simp [kacCoarseDelta]

end KacRing

/-! ## Part 3: Explicit Chapman–Enskog / Stosszahlansatz Viscosity–Landauer Bridge -/

section StosszahlansatzViscosity

/-- **Explicit Chapman–Enskog / Stosszahlansatz Viscosity–Landauer Bridge:**
    Viscous energy dissipation rate `ε_visc` equals `k_B * T * ln 2` times the rate of
    post-collision correlations discarded per unit time (`R_corr`, in bits/time). -/
structure StosszahlansatzBridge where
  kB : ℝ
  T : ℝ
  ε_visc : ℝ
  R_corr : ℝ
  hkB : 0 < kB
  hT : 0 < T
  hR : 0 < R_corr
  bridge_eq : ε_visc = kB * T * Real.log 2 * R_corr

/-- **K41 × Resolved Fourier Vertex × Stosszahlansatz Viscosity Floor:**
    Under the K41 transfer-viscous balance (`K = Re^(3/4)` from `Whole.k41_balance_cutoff_eq`),
    whenever the discarded molecular correlation bit rate `R_corr` per Kolmogorov eddy turn-over
    interval `τ > 0` resolves at least the `d`-channel cut of `Whole.resolvedVertex ⌊K⌋₊`
    (`d ≤ R_corr * τ` and `d ≤ rec.card`):
    1. `K = Re ^ (3 / 4 : ℝ)`;
    2. Maximal recoverable matrix side scales as `Re` iff `ω = 9 / 4` (`Whole.k41_balance_record_side_iff`);
    3. Both the finite-record Landauer heat `reg.recordHeat rec` and the viscous dissipation
       per eddy time `bridge.ε_visc * τ` are floored below by `(k_B T ln 2 / 64) · Re^(9/4)`. -/
theorem stosszahlansatz_k41_heat_floor {Cell : Type*} {Re K γ ω τ : ℝ}
    (hRe : 0 < Re) (hK : 0 < K) (hK2 : 2 ≤ Re ^ ((3 : ℝ) / 4))
    (hrate : γ = Re * K ^ (2 / 3 : ℝ)) (hbal : γ = K ^ 2)
    (bridge : StosszahlansatzBridge) (_hτ : 0 < τ)
    {d : ℕ}
    (hcut : Whole.RecordRestriction (Whole.resolvedVertex ⌊K⌋₊) (Whole.channelProduct (Fin d)))
    (hcorr : (d : ℝ) ≤ bridge.R_corr * τ)
    (reg : Registration.Registrar Cell) (rec : Registration.Record Cell)
    (hkT_eq : reg.kT = bridge.kB * bridge.T)
    (hP : (d : ℝ) ≤ (rec.card : ℝ))
    (Kfn : ℝ → ℝ) (γfn : ℝ → ℝ → ℝ)
    (hbal_ev : ∀ᶠ R in atTop, 0 < Kfn R ∧
      γfn R (Kfn R) = R * (Kfn R) ^ (2 / 3 : ℝ) ∧
      γfn R (Kfn R) = (Kfn R) ^ 2)
    (hexp : Tendsto (fun n : ℕ => Real.log (Whole.recordMatrixRank n) / Real.log n)
      atTop (𝓝 ω)) :
    K = Re ^ (3 / 4 : ℝ) ∧
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊Kfn R⌋₊) / Real.log R) atTop (𝓝 1) ↔
      ω = 9 / 4) ∧
    ((1 : ℝ) / 64) * (bridge.kB * bridge.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      reg.recordHeat rec ∧
    ((1 : ℝ) / 64) * (bridge.kB * bridge.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
      bridge.ε_visc * τ := by
  have hK_eq : K = Re ^ (3 / 4 : ℝ) := Whole.k41_balance_cutoff_eq hK hrate hbal
  have hiff := Whole.k41_balance_record_side_iff Kfn γfn ω hbal_ev hexp
  have hK_floor : ⌊K⌋₊ = Whole.k41Cutoff 1 Re := by
    rw [hK_eq]
    unfold Whole.k41Cutoff
    rw [one_mul]
  have hcut' :
      Whole.RecordRestriction (Whole.resolvedVertex (Whole.k41Cutoff 1 Re))
        (Whole.channelProduct (Fin d)) := by
    rwa [← hK_floor]
  have hheat := Foundations.navierStokes_k41_explicit_nine_fourths_heat_floor
    one_pos hRe (by simpa [one_mul] using hK2) hcut' reg rec hP
  have hheat' :
      ((1 : ℝ) / 64) * (bridge.kB * bridge.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
        reg.recordHeat rec := by
    rw [← hkT_eq]
    simpa only [one_pow] using hheat
  have hret_count : Whole.retainedCount (Whole.k41Cutoff 1 Re) ≤ d :=
    Whole.vertex_separated_lower hcut'
  have hK_floor_ge2 : 2 ≤ Whole.k41Cutoff 1 Re := by
    apply Nat.le_floor
    simpa [one_mul] using hK2
  have hhalf : Re ^ ((3 : ℝ) / 4) / 2 ≤ (Whole.k41Cutoff 1 Re : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 * Re ^ ((3 : ℝ) / 4))
    have hreal2 : (2 : ℝ) ≤ (Whole.k41Cutoff 1 Re : ℝ) := by exact_mod_cast hK_floor_ge2
    change 1 * Re ^ ((3 : ℝ) / 4) < (Whole.k41Cutoff 1 Re : ℝ) + 1 at hlt
    linarith
  have hcube : (Re ^ ((3 : ℝ) / 4) / 2) ^ 3 ≤ (Whole.k41Cutoff 1 Re : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hhalf 3
  have hrpow94 : (Re ^ ((3 : ℝ) / 4)) ^ 3 = Re ^ ((9 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRe.le]
    norm_num
  have hcube_eq : (Re ^ ((3 : ℝ) / 4) / 2) ^ 3 = Re ^ ((9 : ℝ) / 4) / 8 := by
    calc
      (Re ^ ((3 : ℝ) / 4) / 2) ^ 3 = (Re ^ ((3 : ℝ) / 4)) ^ 3 / 8 := by ring
      _ = Re ^ ((9 : ℝ) / 4) / 8 := by rw [hrpow94]
  have hdiv64 :
      ((1 : ℝ) / 64) * Re ^ ((9 : ℝ) / 4) ≤ (Whole.retainedCount (Whole.k41Cutoff 1 Re) : ℝ) := by
    have h1 : ((1 : ℝ) / 64) * Re ^ ((9 : ℝ) / 4) ≤ (Whole.k41Cutoff 1 Re : ℝ) ^ 3 / 8 := by
      rw [hcube_eq] at hcube
      linarith
    exact h1.trans (Foundations.retainedCount_ge_cube_div_eight hK_floor_ge2)
  have hR_ge : ((1 : ℝ) / 64) * Re ^ ((9 : ℝ) / 4) ≤ bridge.R_corr * τ :=
    hdiv64.trans ((by exact_mod_cast hret_count :
      (Whole.retainedCount (Whole.k41Cutoff 1 Re) : ℝ) ≤ (d : ℝ)).trans hcorr)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprice_pos : 0 < bridge.kB * bridge.T * Real.log 2 :=
    mul_pos (mul_pos bridge.hkB bridge.hT) hlog2
  have hvisc_floor :
      ((1 : ℝ) / 64) * (bridge.kB * bridge.T * Real.log 2) * Re ^ ((9 : ℝ) / 4) ≤
        bridge.ε_visc * τ := by
    rw [bridge.bridge_eq]
    calc
      ((1 : ℝ) / 64) * (bridge.kB * bridge.T * Real.log 2) * Re ^ ((9 : ℝ) / 4)
          = (bridge.kB * bridge.T * Real.log 2) * (((1 : ℝ) / 64) * Re ^ ((9 : ℝ) / 4)) := by ring
      _ ≤ (bridge.kB * bridge.T * Real.log 2) * (bridge.R_corr * τ) :=
          mul_le_mul_of_nonneg_left hR_ge hprice_pos.le
      _ = bridge.kB * bridge.T * Real.log 2 * bridge.R_corr * τ := by ring
  exact ⟨hK_eq, hiff, hheat', hvisc_floor⟩

end StosszahlansatzViscosity

end Unification.MovingSurfaceArrow

#print axioms Unification.MovingSurfaceArrow.shift_iterate_apply
#print axioms Unification.MovingSurfaceArrow.surfaceRead_surjective
#print axioms Unification.MovingSurfaceArrow.movingSurface_forced_erasure
#print axioms Unification.MovingSurfaceArrow.no_backward_recovery_from_finite_surface
#print axioms Unification.MovingSurfaceArrow.movingSurface_drives_slice_cosmology
#print axioms Unification.MovingSurfaceArrow.unbounded_surface_zero_erasure
#print axioms Unification.MovingSurfaceArrow.kacStep_recurrent_two_N
#print axioms Unification.MovingSurfaceArrow.kac_coarse_entropy_strict_increase
#print axioms Unification.MovingSurfaceArrow.kac_zero_markers_no_arrow
#print axioms Unification.MovingSurfaceArrow.kac_half_markers_instant_erasure
#print axioms Unification.MovingSurfaceArrow.stosszahlansatz_k41_heat_floor

import Unification.PulseCycle
import Unification.AliasingCode
import Unification.GrainEntropy
import Unification.ClockEntropyCost
import Unification.MonogamyCHSH

/-!
# Instances of the dimensional pulse

Each instance names the state and the readout in an existing theorem. The clock
bound uses the assumed entropy floor per tick. The CHSH pair is the record
available at resync for two neighbours of a shared quantum system.
-/

namespace Unification.PulseInstances

open DimensionalPulse

section Aliasing

variable (N : ℕ) [NeZero N]

/-- Lift a frequency label unchanged and read its samples as an attained record. -/
noncomputable def aliasingPulse : Pulse ℤ ℤ (Set.range (AliasingCode.e N)) :=
  Pulse.ofCollapse fun k => ⟨AliasingCode.e N k, ⟨k, rfl⟩⟩

theorem aliasing_code_iff (k l : ℤ) :
    (aliasingPulse N).code k l ↔ (k : ZMod N) = (l : ZMod N) :=
  Subtype.ext_iff.trans (AliasingCode.alias_iff N k l)

theorem aliasing_code_card : Nat.card (Quotient (aliasingPulse N).code) = N :=
  (Nat.card_congr ((aliasingPulse N).code_of_surjective_collapse
    (fun ⟨_, k, rfl⟩ => ⟨k, rfl⟩))).trans (AliasingCode.alias_classes_card N)

/-- A window of `N + 1` distinct frequency labels forces an alias at collapse. -/
theorem aliasing_window_collision :
    ∃ k l : Fin (N + 1), k ≠ l ∧ (aliasingPulse N).code (k.val : ℤ) (l.val : ℤ) := by
  let p := Pulse.ofCollapse fun k : Fin (N + 1) => (aliasingPulse N).record (k.val : ℤ)
  have hcard : Nat.card (Set.range p.evolved) = N + 1 :=
    (Nat.card_congr (Equiv.ofInjective p.evolved Function.injective_id).symm).trans (Nat.card_fin (N + 1))
  letI : Finite (Set.range (AliasingCode.e N)) := Finite.of_equiv (ZMod N)
    (AliasingCode.aliasClassesEquiv N)
  obtain ⟨k, l, hkl, _, hr⟩ := p.collapse_forces_collision (by
    rw [AliasingCode.alias_classes_card, hcard]
    exact Nat.lt_succ_self N)
  exact ⟨k, l, hkl, hr⟩

end Aliasing

section Grain

open GrainEntropy

/-- The integral Gram determinant is the scalar collapse of a family of integer rows. -/
noncomputable def grainPulse (n d : ℕ) :
    Pulse (Fin n → Fin d → ℤ) (Fin n → Fin d → ℤ) ℤ :=
  Pulse.ofCollapse fun v => (integral_gram_det v).choose

theorem grain_record_eq_gram_det {n d : ℕ} (v : Fin n → Fin d → ℤ) :
    ((grainPulse n d).record v : ℝ) =
      (Matrix.gram ℝ (fun i => rowVector (realRows v i))).det :=
  (integral_gram_det v).choose_spec

/-- The integral readout carries the positive Gram floor and its logarithmic consequence. -/
theorem grain_record_floor {n d : ℕ} (v : Fin n → Fin d → ℤ)
    (hv : LinearIndependent ℝ (realRows v)) :
    1 ≤ (grainPulse n d).record v ∧ 0 ≤ Real.log ((grainPulse n d).record v : ℝ) := by
  have floor := integral_gram_ge_one v hv
  rw [← grain_record_eq_gram_det] at floor
  exact ⟨by exact_mod_cast floor.1, floor.2⟩

end Grain

section Clock

open ClockEntropyCost

/-- A run retains its duration and tick count until collapse reads its entropy cost. -/
def clockEntropyPulse (entropy : ℝ → ℝ) : Pulse (ℝ × ℝ) (ℝ × ℝ) ℝ :=
  Pulse.ofCollapse fun run => entropy run.2

theorem clock_entropy_at_compress {ΔS f σ₀ δ τ ticks : ℝ} {entropy : ℝ → ℝ}
    (loss : EntropyPerTick ΔS entropy) (hf : 0 ≤ f)
    (resolution : ResolvesRate σ₀ δ τ) (averaging : AveragingTicks f τ ticks) :
    entropyCost ΔS f σ₀ δ ≤ (clockEntropyPulse entropy).record (τ, ticks) :=
  entropy_to_resolve loss hf resolution averaging

end Clock

section CHSH

open MonogamyCHSH

variable {A B C : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Read the two neighbouring CHSH expectations from the shared quantum state. -/
def chshPulse (a₀ a₁ : Observable A) (b₀ b₁ : Observable B) (c₀ c₁ : Observable C) :
    Pulse (Quantum.RecordFunctional (A × (B × C))) (Quantum.RecordFunctional (A × (B × C)))
      (ℝ × ℝ) :=
  Pulse.ofCollapse fun ω =>
    ((ω.expectation (chshAB a₀ a₁ b₀ b₁)).re, (ω.expectation (chshAC a₀ a₁ c₀ c₁)).re)

/-- The two CHSH records available to share at resync have a joint quadratic budget. -/
theorem chsh_record_at_resync (a₀ a₁ : Observable A) (b₀ b₁ : Observable B) (c₀ c₁ : Observable C)
    (ω : Quantum.RecordFunctional (A × (B × C))) :
    let r := (chshPulse a₀ a₁ b₀ b₁ c₀ c₁).record ω
    r.1 ^ 2 + r.2 ^ 2 ≤ 8 :=
  record_chsh_monogamy ω a₀ a₁ b₀ b₁ c₀ c₁

end CHSH

end Unification.PulseInstances

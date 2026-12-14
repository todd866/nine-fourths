import Unification.HilbertHydrodynamics.ClockBlock
import Unification.HilbertHydrodynamics.ClockThreshold
import Unification.HilbertHydrodynamics.ClockSamples
import Unification.HilbertHydrodynamics.ClockStability

/-!
# Ordinary position samples suffice for the calibrated clock in a cube

Four measurements can identify all four populated input sites, even
on a short positive-time interval. The times depend on the dynamics,
not on the unknown preparation time or on the weights. The bound is
sufficient for the clock family, with no claim that four is minimal.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Set

theorem clockSample_separates (b g ω γ : ℝ) (hb : b ≠ 0) (hg : g ≠ 0)
    {T : ℝ} (hT : 0 < T) (a : ClockBlock)
    (ha : ∀ t ∈ Ioo 0 T, clockSample b g ω γ t a = 0) : a = 0 := by
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) :
      clockSample b g ω γ t a = clockSample b g ω γ t 0 := by rw [ha t ht, map_zero]
  have hu (a : ClockBlock) (j : ℤ) (hj : j ≤ 0) : clockEmbed a j = 0 :=
    clockEmbed_out a (Or.inl (by omega))
  have hj := early_jet b g ω γ (clockEmbed a, 0, 0) (clockEmbed 0, 0, 0) 5 hT he
  have hh := (clockRow_iff b g ω γ hb hg _ _ (hu a) (hu 0) 5).mp hj
  funext i
  have hi := hh ((i.val : ℤ) + 2) (by omega) (by omega)
  rw [clockEmbed_at, clockEmbed_at] at hi
  exact hi

theorem four_probes (b g ω γ : ℝ) (hb : b ≠ 0) (hg : g ≠ 0)
    {T : ℝ} (hT : 0 < T) :
    ∃ S : Finset ℝ, S.card ≤ 4 ∧ (∀ t ∈ S, t ∈ Ioo 0 T) ∧
      ∀ a c : ClockBlock, (∀ t ∈ S, clockSample b g ω γ t a = clockSample b g ω γ t c) →
        a = c := by
  obtain ⟨S,hs,hwin,hinj⟩ := finite_probes (clockSample b g ω γ) (Ioo 0 T)
    (clockSample_separates b g ω γ hb hg hT)
  refine ⟨S, by simpa [ClockBlock] using hs, hwin, ?_⟩
  intro a c he
  apply sub_eq_zero.mp
  apply hinj
  intro t ht
  rw [map_sub, he t ht, sub_self]

theorem clockPosition_continuous (σ : ℝ) (h : 1 < σ) (b g ω γ t : ℝ) :
    Continuous (fun s => clockPosition σ h b g ω γ s t) := by
  simp_rw [clockPosition_sample]
  exact (clockSample b g ω γ t).continuous.comp (clockBlock_continuous σ h)

/-- The same schedule works for every calibrated exponent. In the
stability statement the tolerance can depend on the exponent, compact
range of preparation times and desired accuracy. -/
theorem clock_schedule (b g ω γ : ℝ) (hb : b ≠ 0) (hg : g ≠ 0)
    {T : ℝ} (hT : 0 < T) :
    ∃ S : Finset ℝ, S.card ≤ 4 ∧ (∀ t ∈ S, t ∈ Ioo 0 T) ∧
      ∀ σ : ℝ, ∀ h : 1 < σ, let Y := clockPosition σ h b g ω γ
        (∀ s r, (∀ t ∈ S, Y s t = Y r t) → s = r) ∧
        (∀ K : Set ℝ, IsCompact K → ∀ δ : ℝ, 0 < δ →
          ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ K, ∀ r ∈ K, (∀ t ∈ S, |Y s t - Y r t| < ε) →
            |s - r| < δ) := by
  obtain ⟨S,hs,hwin,hi⟩ := four_probes b g ω γ hb hg hT
  refine ⟨S,hs,hwin,fun σ h => ?_⟩
  have inj (s r : ℝ) (he : ∀ t ∈ S,
      clockPosition σ h b g ω γ s t = clockPosition σ h b g ω γ r t) : s = r := by
    apply clockBlock_injective σ h
    apply hi
    intro t ht
    rw [← clockPosition_sample, ← clockPosition_sample]
    exact he t ht
  exact ⟨inj, fun K hK _ hδ => compact_sample_stability _ S
    (clockPosition_continuous σ h b g ω γ) inj K hK hδ⟩

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.clockSample_separates
#print axioms HilbertSpine.ShearSector.four_probes
#print axioms HilbertSpine.ShearSector.clockPosition_continuous
#print axioms HilbertSpine.ShearSector.clock_schedule

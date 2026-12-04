import Unification.DepositedFeedback.Cooling

/-!
# A past material deposit and the later Jeans band

Two gas parcels have the same current source, expansion rate, scale factor, and
gravitating density. One received an earlier enrichment pulse. A fixed survival
fraction retains its material between observations. The sound-speed response is
a supplied constitutive law on the inventory interval reached by these histories.
The conclusion concerns growing linear modes of a frozen background and a
continuum of candidate wavenumbers.

The pulse, its delivery to the parcel, survival fraction and cooling response are
physical inputs. No stellar yield, dust transport, cooling chemistry or change in
the expansion history is inferred by the calculation.
-/
namespace Unification.CosmologicalFeedback

/-- A one-time input arriving at observation zero. -/
def enrichmentPulse (w : ℝ) : ℕ → ℝ
  | 0 => w
  | _ + 1 => 0

/-- Fraction `q` of the previous material survives and the contemporary source is added. -/
def materialInventory (q : ℝ) (source : ℕ → ℝ) : ℕ → ℝ
  | 0 => source 0
  | n + 1 => q * materialInventory q source n + source (n + 1)

theorem inventory_after_pulse (q w : ℝ) (t : ℕ) :
    materialInventory q (enrichmentPulse w) t = q^t * w := by
  induction t with
  | zero => simp [materialInventory, enrichmentPulse]
  | succ t ih => simp only [materialInventory, enrichmentPulse, add_zero, ih, pow_succ]; ring

theorem pulse_off_later (w : ℝ) {t : ℕ} (ht : 0 < t) : enrichmentPulse w t = 0 := by
  cases t with
  | zero => exact (Nat.lt_irrefl 0 ht).elim
  | succ t => rfl

/-- Complete loss is a control: no later inventory difference survives delivery. -/
theorem zero_retention_erases_pulse (w : ℝ) {t : ℕ} (ht : 0 < t) :
    materialInventory 0 (enrichmentPulse w) t = materialInventory 0 (enrichmentPulse 0) t := by
  simp [inventory_after_pulse, zero_pow (Nat.ne_of_gt ht)]

/-- At observation `t > 0`, both sources have switched off. The retained positive
inventory lowers the sound speed and opens a nonempty interval of newly growing
wavenumbers on their common background. -/
theorem retained_enrichment_opens_band {H J a q w : ℝ} (sound : ℝ → ℝ)
    (hH : 0 ≤ H) (hJ : 0 < J) (ha : 0 < a) (hw : 0 < w) (hq : 0 < q) (hq' : q ≤ 1)
    (hpos : ∀ z ∈ Set.Icc 0 w, 0 < sound z) (hcool : StrictAntiOn sound (Set.Icc 0 w))
    {t : ℕ} (ht : 0 < t) :
    let enriched := materialInventory q (enrichmentPulse w) t
    let pristine := materialInventory q (enrichmentPulse 0) t
    let old := jeansWavenumber a J (sound pristine)
    let newCut := jeansWavenumber a J (sound enriched)
    enrichmentPulse w t = 0 ∧ enrichmentPulse 0 t = 0 ∧
    pristine = 0 ∧ 0 < enriched ∧ enriched ≤ w ∧ sound enriched < sound pristine ∧
    old < newCut ∧ (∃ k, 0 < k ∧ old < k ∧ k < newCut) ∧
    ∀ k, old ≤ k → k < newCut →
      HasGrowingRate H J a (sound enriched) k ∧ ¬HasGrowingRate H J a (sound pristine) k := by
  dsimp only
  simp only [inventory_after_pulse, mul_zero]
  have retained : 0 < q^t * w := mul_pos (pow_pos hq _) hw
  have bounded : q^t * w ≤ w := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hq.le hq') hw.le
  have member : q^t * w ∈ Set.Icc 0 w := ⟨retained.le, bounded⟩
  have cooler := hcool (show (0 : ℝ) ∈ Set.Icc 0 w from ⟨le_rfl, hw.le⟩) member retained
  exact ⟨pulse_off_later w ht, pulse_off_later 0 ht, trivial, retained, bounded, cooler,
    cooling_opens_jeans_band hH hJ ha (hpos _ member) cooler⟩

end Unification.CosmologicalFeedback

#print axioms Unification.CosmologicalFeedback.inventory_after_pulse
#print axioms Unification.CosmologicalFeedback.pulse_off_later
#print axioms Unification.CosmologicalFeedback.zero_retention_erases_pulse
#print axioms Unification.CosmologicalFeedback.retained_enrichment_opens_band

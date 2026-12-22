import Unification.RegistrationHeat.Pencil
import Unification.AreaFromCut

/-!
# Lost registrations across a lattice cut scale with the cross-section, not the volume

**MODEL** (nearest-neighbour registration). Registrars sit on the sites of a box
`w × h × (l + r + 2)` (`AreaFromCut.Site`); each registers only its nearest neighbours, through the
links of `AreaFromCut.cubicLinks`. The horizon is the plane between layers `l` and `l + 1`. The
outside registers the inside only through links that cross the plane, so the registrations it can
no longer make once the plane is a horizon are those carried by the crossing links: one emitter per
crossing link, ticking at its thermal tick, with its own crossing reading.

**THEOREMS.**
* `cutFamily`: that family of emitters, an `EmitterFamily` indexed by links, whose emitters are
  the crossing links of the cut.
* `cut_card`: there are exactly `w h` of them, whatever the depths `l` and `r` on either side
  (`AreaFromCut.planar_cut_count`); `site_card`: the box has `w h (l + r + 2)` registrars.
* `cut_bits`: if the pencil starts at its bifurcation, every crossing emitter is across by the end
  of the interval, with one tick `τ₀` and one window `Δ` of own proper time after crossing, then
  the pencil's bits are `w h · Δ / τ₀`. They do not depend on `l` or `r`: proportional to the
  cross-section `w h`, not to the number of registrars `w h (l + r + 2)` behind and in front.
* `cut_bits_depth_free`: two boxes with the same cross-section and different depths lose the same
  bits.

**What this proves and what it does not.** In this model area scaling is a theorem: deeper
registrars contribute nothing because none of their links crosses. The link from the
cross-section `w h` to Jacobson's area change `δA = c (k·R k)` of a pencil is not shown; it is the
**NAMED HYPOTHESIS** `LostRegistrars.LostBitsPerArea` in `RegistrationHeat/Pencil.lean`, and on the
whole null cone it cannot be met by a whole number of crossings with fixed bits each
(`integer_crossings_vanish`).
-/

namespace Unification.RegistrationCore.HorizonPencil

open AreaFromCut

variable (w h l r : ℕ)

/-- One emitter per link crossing the plane between layers `l` and `l + 1`. -/
noncomputable def cutFamily (emitter : Site w h l r × Site w h l r → Emitter)
    (clock : Site w h l r × Site w h l r → ℝ → ℝ) (clock_mono : ∀ e, Monotone (clock e)) :
    EmitterFamily (Site w h l r × Site w h l r) where
  emitters := crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r))
  emitter := emitter
  clock := clock
  clock_mono := clock_mono

/-- **THEOREM**. There are `w h` crossing emitters, independently of the depths `l` and `r`. -/
theorem cut_card (emitter : Site w h l r × Site w h l r → Emitter)
    (clock : Site w h l r × Site w h l r → ℝ → ℝ) (clock_mono : ∀ e, Monotone (clock e)) :
    (cutFamily w h l r emitter clock clock_mono).emitters.card = w * h :=
  planar_cut_count w h l r

/-- **THEOREM**. The box holds `w h (l + r + 2)` registrars. -/
theorem site_card : Fintype.card (Site w h l r) = w * h * (l + r + 2) := by
  simp [Site, mul_assoc]

/-- **THEOREM** (cross-section, not volume). If no crossing emitter is behind at the start, every
one is across by the end, all tick at `τ₀` and each has the window `Δ` of its own proper time from
crossing to the end, then the pencil's bits are `w h · Δ / τ₀`. -/
theorem cut_bits (emitter : Site w h l r × Site w h l r → Emitter)
    (clock : Site w h l r × Site w h l r → ℝ → ℝ) (clock_mono : ∀ e, Monotone (clock e))
    {p q τ₀ Δ : ℝ} (hpq : p ≤ q)
    (hstart : ∀ e ∈ crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r)),
      clock e p ≤ (emitter e).cross)
    (hend : ∀ e ∈ crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r)),
      (emitter e).cross ≤ clock e q)
    (htick : ∀ e ∈ crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r)),
      (emitter e).ledger.thermalTick = τ₀)
    (hwin : ∀ e ∈ crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r)),
      clock e q - (emitter e).cross = Δ) :
    (cutFamily w h l r emitter clock clock_mono).pencilCount.elapsed p q = (w * h : ℕ) * (Δ / τ₀) := by
  set F := cutFamily w h l r emitter clock clock_mono
  have hall : F.crossedBy q = F.emitters := Finset.filter_true_of_mem fun e he => hend e he
  rw [F.pencilBits_uniform hpq hstart (fun e he => htick e (Finset.mem_of_mem_filter e he))
    (fun e he => hwin e (Finset.mem_of_mem_filter e he)), hall, cut_card]

/-- **THEOREM**. Two boxes with the same cross-section `w h` and any depths, under the hypotheses of
`cut_bits` with the same `τ₀` and `Δ`, lose the same number of bits. -/
theorem cut_bits_depth_free {l' r' : ℕ}
    (e₁ : Site w h l r × Site w h l r → Emitter) (c₁ : Site w h l r × Site w h l r → ℝ → ℝ)
    (m₁ : ∀ e, Monotone (c₁ e))
    (e₂ : Site w h l' r' × Site w h l' r' → Emitter) (c₂ : Site w h l' r' × Site w h l' r' → ℝ → ℝ)
    (m₂ : ∀ e, Monotone (c₂ e)) {p q τ₀ Δ : ℝ} (hpq : p ≤ q)
    (hs₁ : ∀ e ∈ crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r)), c₁ e p ≤ (e₁ e).cross)
    (he₁ : ∀ e ∈ crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r)), (e₁ e).cross ≤ c₁ e q)
    (ht₁ : ∀ e ∈ crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r)),
      (e₁ e).ledger.thermalTick = τ₀)
    (hw₁ : ∀ e ∈ crossing (cubicLinks w h l r) (lowerSide (l := l) (r := r)),
      c₁ e q - (e₁ e).cross = Δ)
    (hs₂ : ∀ e ∈ crossing (cubicLinks w h l' r') (lowerSide (l := l') (r := r')),
      c₂ e p ≤ (e₂ e).cross)
    (he₂ : ∀ e ∈ crossing (cubicLinks w h l' r') (lowerSide (l := l') (r := r')),
      (e₂ e).cross ≤ c₂ e q)
    (ht₂ : ∀ e ∈ crossing (cubicLinks w h l' r') (lowerSide (l := l') (r := r')),
      (e₂ e).ledger.thermalTick = τ₀)
    (hw₂ : ∀ e ∈ crossing (cubicLinks w h l' r') (lowerSide (l := l') (r := r')),
      c₂ e q - (e₂ e).cross = Δ) :
    (cutFamily w h l r e₁ c₁ m₁).pencilCount.elapsed p q =
      (cutFamily w h l' r' e₂ c₂ m₂).pencilCount.elapsed p q := by
  rw [cut_bits w h l r e₁ c₁ m₁ hpq hs₁ he₁ ht₁ hw₁, cut_bits w h l' r' e₂ c₂ m₂ hpq hs₂ he₂ ht₂ hw₂]

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.cut_card
#print axioms Unification.RegistrationCore.HorizonPencil.site_card
#print axioms Unification.RegistrationCore.HorizonPencil.cut_bits
#print axioms Unification.RegistrationCore.HorizonPencil.cut_bits_depth_free

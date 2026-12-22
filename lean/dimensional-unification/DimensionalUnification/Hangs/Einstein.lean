import DimensionalUnification.Core.Chain
import DimensionalUnification.Hangs.Curvature
import DimensionalUnification.Hangs.QuasiStatic
import DimensionalUnification.Hangs.ChainWitness

/-!
# Einstein's equation from finite reversible exchanges

The core says that no crossing wastes heat exactly when Einstein's equation holds. It takes the second law as given, lets a
record be blanked perfectly at no waste, and takes the curvature identities as given. Here the same equation is reached with
none of those three.

A crossing at a point of a real spacetime is **reversible in the limit** (`Reversible`) when, to any accuracy, some finite
quantum record is cleared by some finite reversible exchange with a bath at the horizon's temperature, so that

* the entropy of the record is `η δA`,
* the heat released is the energy `δQ` that crosses, and
* nothing is wasted.

`einstein_iff_reversible`: every null crossing at every point is reversible in the limit **exactly when** the metric's own
curvature obeys Einstein's equation, with one `Λ` and `G = 1/(4ħη)`, and gravity focuses light.

No single finite exchange is enough: one that lowers the entropy always wastes something
(`SecondLaw.ReversibleExchange.second_law_strict`). What it wastes is measured by the equation itself.
`waste_is_the_defect`: an exchange that matches area and energy exactly leaves `8πG T_ab k^a k^b - R_ab k^a k^b` equal to
its waste, in units of `T_U η c`.

**What is still assumed.** The stress tensor is conserved, `δQ = κ c T_ab k^a k^b`, the bath is at `T_U = ħκ/2π`, and the two
identifications above: the record's entropy is `η δA`, and its heat is `δQ`.
-/

namespace DimensionalUnification.Geometry.Spacetime

open DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.S6
open DimensionalUnification.SecondLaw DimensionalUnification.Chain
open Matrix

noncomputable section

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- The bath that the horizon at `p` supplies. -/
def bath (p : Vec d) : ThermalBath := horizonBath ((S.field K).horizon p)

/-- The energy that crosses at `p` along `k`. -/
def heatAcross (p k : Vec d) : ℝ := ((S.field K).horizon p).deltaQ k

/-- The entropy that area stands for: `η δA`. -/
def areaEntropy (p k : Vec d) : ℝ := K.η * S.deltaA K.c p k

/-- One finite crossing: a quantum state, and a reversible exchange with a finite bath that starts from its record. -/
structure FiniteCrossing (b : ThermalBath) where
  n : ℕ
  ψ : Fin n → ℂ
  unit : ∑ i, Complex.normSq (ψ i) = 1
  B : Type
  [fin : Fintype B]
  [non : Nonempty B]
  exchange : ReversibleExchange (Fin n) B b
  starts : exchange.initial = bornDist ψ unit

attribute [instance] FiniteCrossing.fin FiniteCrossing.non

namespace FiniteCrossing

variable {b : ThermalBath} (X : FiniteCrossing b)

/-- The entropy of the record that the quantum state leaves. -/
def recorded : ℝ := shannonEntropy (bornDist X.ψ X.unit)

/-- The entropy still in the record at the end. -/
def left : ℝ := shannonEntropy X.exchange.final

def heat : ℝ := X.exchange.heat

/-- The heat beyond the least possible, `k_B T` times the residue that the exchange leaves in the bath. -/
def waste : ℝ := b.kT * X.exchange.residue

theorem heat_eq : X.heat = b.kT * (X.recorded - X.left) + X.waste := by
  rw [heat, X.exchange.heat_balance, X.starts]
  rfl

theorem waste_nonneg : 0 ≤ X.waste :=
  mul_nonneg b.hkT.le X.exchange.residue_nonneg

end FiniteCrossing

/-- The heat `Q` and the entropy `A` are **approached** at the bath `b`: to any accuracy, some finite reversible exchange clears a
quantum record of entropy `A`, releases `Q` and wastes nothing. -/
def Approached (b : ThermalBath) (Q A : ℝ) : Prop :=
  ∀ ε > 0, ∃ X : FiniteCrossing b, |X.recorded - A| < ε ∧ |X.heat - Q| < ε ∧ X.left < ε ∧ X.waste < ε

/-- The crossing at `p` along `k` is reversible in the limit. -/
def Reversible (p k : Vec d) : Prop := Approached (S.bath K p) (S.heatAcross K p k) (S.areaEntropy K p k)

/-- **The waste is the defect in Einstein's equation.** Whatever the metric, an exchange that starts from a record of entropy
`η δA`, clears `η δA` of it and releases `δQ` wastes `T_U η c (8πG T - R)(k, k)`. -/
theorem waste_is_the_defect {p k : Vec d} (hk : IsNull k) (X : FiniteCrossing (S.bath K p))
    (harea : X.recorded - X.left = S.areaEntropy K p k) (hheat : X.heat = S.heatAcross K p k) :
    X.waste = (S.bath K p).kT * K.η * K.c *
      (8 * Real.pi * newtonG K.ħ K.η * (k ⬝ᵥ (S.That p *ᵥ k)) - k ⬝ᵥ (S.Rhat p *ᵥ k)) := by
  have h := X.heat_eq
  rw [harea, hheat, areaEntropy, S.deltaA_eq K.c p k hk] at h
  have hQ : S.heatAcross K p k = (K.κ p * K.c) * (k ⬝ᵥ (S.That p *ᵥ k)) := rfl
  have hT : (S.bath K p).kT = K.ħ * K.κ p / (2 * Real.pi) := rfl
  have hħ := K.ħ_pos.ne'
  have hη := K.η_pos.ne'
  have hπ := Real.pi_pos.ne'
  have hcoef : (S.bath K p).kT * K.η * K.c * (8 * Real.pi * newtonG K.ħ K.η) = K.κ p * K.c := by
    rw [hT, newtonG]
    field_simp
    ring
  rw [mul_sub, ← mul_assoc, hcoef, ← hQ]
  linarith

/-- To be approached means that the heat is `k_B T` times the entropy, and that the entropy is not negative. -/
theorem approached_iff {b : ThermalBath} {Q A : ℝ} : Approached b Q A ↔ Q = b.kT * A ∧ 0 ≤ A := by
  have hT := b.hkT
  constructor
  · intro h
    constructor
    · by_contra hne
      have hgap : 0 < |Q - b.kT * A| := abs_pos.mpr (sub_ne_zero.mpr hne)
      set g := |Q - b.kT * A| with hg
      obtain ⟨X, h1, h2, h3, h4⟩ := h (g / (2 + 2 * b.kT)) (by positivity)
      set ε := g / (2 + 2 * b.kT) with hε
      have hεg : ε * (2 + 2 * b.kT) = g := by rw [hε]; field_simp
      have hl : 0 ≤ X.left := shannonEntropy_nonneg _
      have hw := X.waste_nonneg
      have hb := X.heat_eq
      have key : Q - b.kT * A =
          -(X.heat - Q) + b.kT * (X.recorded - A) -
            b.kT * X.left + X.waste := by rw [hb]; ring
      obtain ⟨a1, a2⟩ := abs_lt.mp h1
      obtain ⟨b1, b2⟩ := abs_lt.mp h2
      have c1 := mul_lt_mul_of_pos_left a1 hT
      have c2 := mul_lt_mul_of_pos_left a2 hT
      have c3 := mul_lt_mul_of_pos_left h3 hT
      have c4 := mul_nonneg hT.le hl
      have : g < ε * (2 + 2 * b.kT) := by
        rw [hg, key, abs_lt]
        constructor <;> nlinarith
      linarith
    · by_contra hneg
      push Not at hneg
      obtain ⟨X, h1, -, -, -⟩ := h (-A) (by linarith)
      have h0 : 0 ≤ X.recorded := shannonEntropy_nonneg _
      have := (abs_lt.mp h1).2
      linarith
  · rintro ⟨hbal, hpos⟩ ε hε
    obtain ⟨n, ψ, hψ, hn, hH⟩ := exists_registered hpos
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    set δ := ε / (1 + b.kT) with hδdef
    have hδ : 0 < δ := by positivity
    have hδε : δ * (1 + b.kT) = ε := by rw [hδdef]; field_simp
    obtain ⟨B, iB, nB, X, hi, -, hfin, hheat⟩ :=
      floor_is_the_limit b (bornDist ψ hψ) (⟨0, hn⟩ : Fin n) hδ
    let Y : FiniteCrossing b :=
      { n := n, ψ := ψ, unit := hψ, B := B, fin := iB, non := nB, exchange := X, starts := hi }
    have hrec : Y.recorded = A := hH
    have hb := Y.heat_eq
    have hw := Y.waste_nonneg
    have hl : 0 ≤ Y.left := shannonEntropy_nonneg _
    have hl' : Y.left < δ := hfin
    have hh : Y.heat < b.kT * Y.recorded + δ := hheat
    have hkl := mul_lt_mul_of_pos_left hl' hT
    have hkl0 := mul_nonneg hT.le hl
    rw [hrec] at hb hh
    refine ⟨Y, by rw [hrec, sub_self, abs_zero]; exact hε, ?_, by nlinarith, by nlinarith⟩
    rw [hbal, abs_lt]
    constructor <;> nlinarith

/-- Reversible in the limit means that heat balances area, and that area does not shrink. -/
theorem reversible_iff (p k : Vec d) :
    S.Reversible K p k ↔
      S.heatAcross K p k = (S.bath K p).kT * S.areaEntropy K p k ∧ 0 ≤ S.areaEntropy K p k :=
  approached_iff

/-- **Einstein's equation says that horizons are crossed reversibly.** Every null crossing at every point is a limit of finite
reversible exchanges exactly when the metric's own curvature obeys Einstein's equation, with one `Λ` and `G = 1/(4ħη)`, and
light is focused in every null direction. -/
theorem einstein_iff_reversible (hd : 3 ≤ d) :
    (∀ p k, IsNull k → S.Reversible K p k) ↔
      (∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b) ∧
      ∀ p k, IsNull k → 0 ≤ k ⬝ᵥ (S.Rhat p *ᵥ k) := by
  rw [← S.clausius_iff_einstein K hd]
  have key : ∀ p k, IsNull k → (S.Reversible K p k ↔
      ((S.field K).horizon p).deltaQ k = ((S.field K).horizon p).TU * K.η * ((S.field K).horizon p).deltaA k ∧
        0 ≤ k ⬝ᵥ (S.Rhat p *ᵥ k)) := fun p k hk => by
    rw [reversible_iff]
    refine and_congr ?_ ?_
    · rw [areaEntropy, ← mul_assoc]
      rfl
    · rw [areaEntropy, S.deltaA_eq K.c p k hk, ← mul_assoc]
      exact mul_nonneg_iff_of_pos_left (mul_pos K.η_pos K.c_pos)
  exact ⟨fun h => ⟨fun p k hk => ((key p k hk).mp (h p k hk)).1, fun p k hk => ((key p k hk).mp (h p k hk)).2⟩,
    fun h p k hk => (key p k hk).mpr ⟨h.1 p k hk, h.2 p k hk⟩⟩

end

end DimensionalUnification.Geometry.Spacetime

#print axioms DimensionalUnification.Geometry.Spacetime.waste_is_the_defect
#print axioms DimensionalUnification.Geometry.Spacetime.reversible_iff
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_iff_reversible

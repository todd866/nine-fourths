import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Unification.Collapse
import Unification.QuantumClassical

/-!
# Resolved scales and nested clocks

This models the frequency hierarchy proposed by Hameroff, Bandyopadhyay and Lauretta
(2026, DOI 10.53765/20512201.33.1.211). Empirical tests of Orch OR are outside its scope.

**Proof.** For fixed spatial dimension, the resolved cell count and scale ratio determine
each other in the divergence limit. Finite frequency ladders have a positive common
period exactly when their ratios are rational. An irrational pair has a dense real-time
orbit on the two-torus. A common period supplies a shared phase readout in the model.
Independence from clock-origin shifts is a separate condition on pair-data observables.

**Reading.** Hameroff's emphasis on scale agrees with the dimensionality account when
dimension means the number of resolved degrees of freedom. The accounts differ on the
role of a shared period. In the strict periodic sense used here, a time crystal whose
levels are commensurate is clocked. The whole-based account predicts that living
hierarchies lie in the unlocked regime. An irrational ratio alone supplies neither a
nonzero separating test nor a biological mechanism.
-/

namespace Unification.Scale

open Filter Topology
open scoped BigOperators

/-- The resolved degree count in the equal-cell scaling model, with a real-valued count
and fixed spatial dimension `d`. -/
noncomputable def resolvedDegrees (d : ℕ) (L η : ℝ) : ℝ :=
  (L / η) ^ d

/-- For fixed positive dimension and positive scales, divergence of the count to infinity
is equivalent to the relative cutoff tending to zero. -/
theorem resolvedDegrees_tendsto_atTop_iff {ι : Type*} {l : Filter ι}
    {d : ℕ} (hd : 1 ≤ d) (L η : ι → ℝ)
    (hL : ∀ i, 0 < L i) (hη : ∀ i, 0 < η i) :
    Tendsto (fun i => resolvedDegrees d (L i) (η i)) l atTop ↔
      Tendsto (fun i => η i / L i) l (𝓝 0) := by
  have hd' : d ≠ 0 := by omega
  constructor
  · intro h
    have hrange : Tendsto (fun i => L i / η i) l atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [tendsto_atTop.1 h (max b 0 ^ d)] with i hi
      exact (le_max_left b 0).trans
        ((pow_le_pow_iff_left₀ (le_max_right b 0) (div_nonneg (hL i).le (hη i).le) hd').mp hi)
    have hinv : Tendsto (fun i => (L i / η i)⁻¹) l (𝓝 0) := hrange.inv_tendsto_atTop
    simpa only [inv_div] using hinv
  · intro h
    have hright : Tendsto (fun i => η i / L i) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun i => div_pos (hη i) (hL i)⟩
    have hrange : Tendsto (fun i => L i / η i) l atTop := by
      simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hright
    exact (tendsto_pow_atTop hd').comp hrange

/-- Arbitrarily large counts correspond to arbitrarily small positive relative cutoffs.
This version makes no claim about convergence along an ordering of the family. -/
theorem resolvedDegrees_unbounded_iff {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    (L η : ι → ℝ) (hL : ∀ i, 0 < L i) (hη : ∀ i, 0 < η i) :
    (∀ B : ℝ, ∃ i, B < resolvedDegrees d (L i) (η i)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ i, η i / L i < ε := by
  have hd' : d ≠ 0 := by omega
  constructor
  · intro h ε hε
    obtain ⟨i, hi⟩ := h (ε⁻¹ ^ d)
    have hlarge := (pow_lt_pow_iff_left₀ (inv_nonneg.mpr hε.le)
      (div_nonneg (hL i).le (hη i).le) hd').mp hi
    have hsmall := (inv_lt_inv₀ (div_pos (hL i) (hη i)) (inv_pos.mpr hε)).2 hlarge
    exact ⟨i, by simpa only [inv_div, inv_inv] using hsmall⟩
  · intro h B
    let b : ℝ := max B 1
    have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    obtain ⟨i, hi⟩ := h (b⁻¹) (inv_pos.mpr hb)
    have hlarge : b < L i / η i := by
      simpa only [inv_inv, inv_div] using
        (inv_lt_inv₀ (inv_pos.mpr hb) (div_pos (hη i) (hL i))).2 hi
    have hbpow : b ≤ b ^ d := le_self_pow₀ (le_max_right B 1) hd'
    exact ⟨i, ((le_max_left B 1).trans hbpow).trans_lt (pow_lt_pow_left₀ hlarge hb.le hd')⟩

/-- Under the Kolmogorov 1941 scale law, the `d`-dimensional cell model has Reynolds
exponent `3d/4`. The same exponent is the ordinary-viscosity dimension dial. Applying
the per-axis law to arbitrary `d` here is a scaling model. -/
theorem resolvedDegrees_k41 (k : Turbulence.KolmogorovScaling) (d : ℕ) :
    resolvedDegrees d k.L k.η = k.Re ^ ((3 : ℝ) * d / 4) ∧
      Turbulence.cellExpRat (d : ℚ) 1 = 3 * d / 4 := by
  refine ⟨?_, (Collapse.dimension_dial (d : ℚ) 1).2.1⟩
  unfold resolvedDegrees
  rw [k.k41_scale, ← Real.rpow_natCast, ← Real.rpow_mul k.hRe.le]
  congr 1
  ring

/-- A finite ideal oscillator hierarchy as in the nested-clock picture of Hameroff,
Bandyopadhyay and Lauretta (2026). Frequencies are measured in cycles per unit time. -/
structure Hierarchy (m : ℕ) where
  /-- The frequencies at the `m + 1` levels of the idealized hierarchy. -/
  frequency : Fin (m + 1) → ℝ
  /-- Positivity of each modeled oscillator frequency (Hameroff et al., 2026). -/
  frequency_pos : ∀ j, 0 < frequency j

/-- A geometric ladder is one example of a hierarchy in the self-similar picture. -/
def Hierarchy.geometric (m : ℕ) (base ratio : ℝ) (hbase : 0 < base) (hratio : 0 < ratio) :
    Hierarchy m where
  frequency j := base * ratio ^ (j : ℕ)
  frequency_pos _ := mul_pos hbase (pow_pos hratio _)

/-- Angles measured in turns, modulo one. -/
abbrev Turn := AddCircle (1 : ℝ)

/-- The joint phase with all levels initially at zero. Arbitrary initial phases
translate this trajectory on the torus. -/
def Hierarchy.phase {m : ℕ} (h : Hierarchy m) (t : ℝ) : Fin (m + 1) → Turn :=
  fun j => (↑(h.frequency j * t) : Turn)

/-- A positive joint return time for the ideal hierarchy. -/
def Hierarchy.IsCommonPeriod {m : ℕ} (h : Hierarchy m) (T : ℝ) : Prop :=
  0 < T ∧ ∀ j, h.phase T j = 0

/-- A return of the full phase between distinct real parameters forces every pair
of frequencies to have rational ratio. -/
theorem Hierarchy.rational_ratio_of_phase_eq {m : ℕ} (h : Hierarchy m) {s t : ℝ}
    (hst : s ≠ t) (hphase : h.phase s = h.phase t) (i j : Fin (m + 1)) :
    ∃ q : ℚ, h.frequency i / h.frequency j = (q : ℝ) := by
  have hcycles (k : Fin (m + 1)) : ∃ n : ℤ, (n : ℝ) = h.frequency k * (s - t) := by
    have hk : (↑(h.frequency k * (s - t)) : Turn) = 0 := by
      rw [mul_sub, AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun hphase k)
    simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff 1).1 hk
  obtain ⟨a, ha⟩ := hcycles i
  obtain ⟨b, hb⟩ := hcycles j
  have hb' : (b : ℝ) ≠ 0 := by
    rw [hb]
    exact mul_ne_zero (h.frequency_pos j).ne' (sub_ne_zero.mpr hst)
  refine ⟨(a : ℚ) / (b : ℚ), ?_⟩
  push_cast
  rw [ha, hb, mul_div_mul_right _ _ (sub_ne_zero.mpr hst)]

/-- A finite hierarchy has a common period exactly when all frequency ratios are
rational. Multiplying by the product of the denominators clears all cycles at once. -/
theorem Hierarchy.common_period_iff_rational_ratios {m : ℕ} (h : Hierarchy m) :
    (∃ T, h.IsCommonPeriod T) ↔
      ∀ i j, ∃ q : ℚ, h.frequency i / h.frequency j = (q : ℝ) := by
  classical
  constructor
  · rintro ⟨T, hT, hphase⟩
    apply h.rational_ratio_of_phase_eq hT.ne'
    funext k
    simpa [Hierarchy.phase] using hphase k
  · intro hrat
    choose q hq using fun i => hrat i 0
    let D : ℕ := ∏ k, (q k).den
    have hD : 0 < D := Finset.prod_pos fun k _ => (q k).den_pos
    refine ⟨(D : ℝ) / h.frequency 0, div_pos (by exact_mod_cast hD) (h.frequency_pos 0), ?_⟩
    intro k
    let E : ℕ := ∏ j ∈ Finset.univ.erase k, (q j).den
    have hDE : E * (q k).den = D := Finset.prod_erase_mul _ _ (Finset.mem_univ k)
    have hden : ((q k).den : ℝ) ≠ 0 := by exact_mod_cast (q k).den_nz
    apply (AddCircle.coe_eq_zero_iff 1).2
    refine ⟨(q k).num * (E : ℤ), ?_⟩
    rw [mul_div_left_comm, hq k, Rat.cast_def, ← hDE]
    push_cast
    rw [zsmul_eq_mul]
    push_cast
    field_simp

/-- A single irrational ratio rules out any exact return of the joint phase, and in
particular rules out a positive common period. -/
theorem Hierarchy.no_return_of_irrational_ratio {m : ℕ} (h : Hierarchy m)
    {i j : Fin (m + 1)} (hirr : Irrational (h.frequency i / h.frequency j)) :
    Function.Injective h.phase ∧ ¬ ∃ T, h.IsCommonPeriod T := by
  have hratio : ¬ ∃ q : ℚ, h.frequency i / h.frequency j = (q : ℝ) := by
    rintro ⟨q, hq⟩
    exact hirr ⟨q, hq.symm⟩
  exact ⟨fun s t hst => by
    by_contra hne
    exact hratio (h.rational_ratio_of_phase_eq hne hst i j),
    fun hT => hratio ((h.common_period_iff_rational_ratios.mp hT) i j)⟩

/-- The real-time trajectory of an irrational pair is dense in the two-torus.
Holding the second phase fixed leaves integer turns of the second oscillator,
which rotate the first by the irrational frequency ratio. -/
theorem Hierarchy.dense_pair_orbit {m : ℕ} (h : Hierarchy m)
    {i j : Fin (m + 1)} (hirr : Irrational (h.frequency i / h.frequency j)) :
    DenseRange (fun t => (h.phase t i, h.phase t j)) := by
  let r := h.frequency i / h.frequency j
  have hdense : DenseRange (fun n : ℤ => n • (↑r : Turn)) :=
    AddCircle.denseRange_zsmul_coe_iff.2 (by simpa [r] using hirr)
  refine dense_iff_inter_open.2 fun U hU ⟨⟨x, y⟩, hxy⟩ => ?_
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  let s := b / h.frequency j
  let slice : Turn → Turn × Turn := fun a => (a + h.phase s i, (b : Turn))
  have hs : Continuous slice := (continuous_id.add continuous_const).prodMk continuous_const
  have hpre : (slice ⁻¹' U).Nonempty := ⟨x - h.phase s i, by simpa [slice] using hxy⟩
  obtain ⟨_, ha, n, rfl⟩ :=
    dense_iff_inter_open.1 hdense (slice ⁻¹' U) (hU.preimage hs) hpre
  refine ⟨_, ha, s + (n : ℝ) / h.frequency j, ?_⟩
  have hj := (h.frequency_pos j).ne'
  apply Prod.ext
  · change (↑(h.frequency i * (s + (n : ℝ) / h.frequency j)) : Turn) =
      n • (↑r : Turn) + (↑(h.frequency i * s) : Turn)
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add]
    congr 1
    dsimp [r]
    rw [zsmul_eq_mul]
    ring
  · change (↑(h.frequency j * (s + (n : ℝ) / h.frequency j)) : Turn) = (b : Turn)
    rw [show h.frequency j * (s + (n : ℝ) / h.frequency j) = b + n by
      dsimp [s]
      field_simp]
    rw [AddCircle.coe_add]
    have hn : ((n : ℝ) : Turn) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp [zsmul_eq_mul]⟩
    rw [hn, add_zero]

/-- For a hierarchy with a common period, the single periodic clock reading
`t mod T` determines every level's phase. This is an ideal shared reference
in the oscillator model. -/
theorem Hierarchy.phase_readout_of_common_period {m : ℕ} (h : Hierarchy m) {T : ℝ}
    (hT : h.IsCommonPeriod T) :
    ∃ read : AddCircle T → Fin (m + 1) → Turn, ∀ t : ℝ, read (t : AddCircle T) = h.phase t := by
  refine ⟨Quotient.lift h.phase ?_, fun _ => rfl⟩
  intro s t hst
  have hst' : (s : AddCircle T) = (t : AddCircle T) := Quotient.sound hst
  have hz : (↑(s - t) : AddCircle T) = 0 := by
    rw [AddCircle.coe_sub, hst', sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff T).1 hz
  funext j
  apply sub_eq_zero.mp
  change (↑(h.frequency j * s) : Turn) - (↑(h.frequency j * t) : Turn) = 0
  rw [← AddCircle.coe_sub, ← mul_sub, ← hn, zsmul_eq_mul, mul_left_comm, ← zsmul_eq_mul,
    AddCircle.coe_zsmul]
  change n • h.phase T j = 0
  rw [hT.2 j, zsmul_zero]

/-- If a common reset is used as the model's synchronising process, the
`Clocks.CentralClock` section gives invariant entry readouts that recover the
pair-data orbit. This ideal process represents a shared origin convention.
Physical signalling and single-part factorisation require separate hypotheses. -/
theorem Hierarchy.clocked_pair_entries_of_common_period {m : ℕ} (h : Hierarchy m) {T : ℝ}
    (hT : h.IsCommonPeriod T) :
    ∃ C : Clocks.CentralClock (Fin (m + 1)) ℂ,
      (∀ i j, Clocks.ShiftInvariantAll (fun X => C.fix X i j)) ∧
      ∀ q, Clocks.orbitOf (C.stateOfOrbit q) = q := by
  let sync : Clocks.SyncProcess (Fin (m + 1)) :=
    { carrier := {P : ℝ // h.IsCommonPeriod P}
      realised := ⟨⟨T, hT⟩⟩
      connects := fun i j => ∃ P : ℝ, 0 < P ∧ h.phase P i = 0 ∧ h.phase P j = 0
      all_connected := fun i j => ⟨T, hT.1, hT.2 i, hT.2 j⟩ }
  let C : Clocks.CentralClock (Fin (m + 1)) ℂ := Clocks.CentralClock.ofSync sync
  exact ⟨C, C.entry_shiftInvariant, C.orbitOf_stateOfOrbit⟩

/-- If a pair is incommensurate, there is no joint periodic clock. In the independent
clock-origin gauge of `Clocks`, a readout on nonzero pair data is clock-free exactly
when it factors through closed loop products. The gauge specifies which changes of
origin the readout must respect, independently of the physical time orbit. -/
theorem Hierarchy.unlocked_loop_readouts {m : ℕ} (h : Hierarchy m)
    {i j : Fin (m + 1)} (hirr : Irrational (h.frequency i / h.frequency j)) {α : Type*}
    (F : Clocks.NonzeroPairData (Fin (m + 1)) ℂ → α) :
    (¬ ∃ T, h.IsCommonPeriod T) ∧
      (Clocks.ShiftInvariant F ↔
        ∃ g : ((n : ℕ) → (Fin (n + 1) → Fin (m + 1)) → ℂ) → α,
          ∀ X, F X = g (fun _ c => Clocks.cycleProd X.1 c)) :=
  ⟨(h.no_return_of_irrational_ratio hirr).2, Clocks.shiftInvariant_iff_factors_through_cycles F⟩

/-- If an unlocked hierarchy is supplied with a law carrying H1's nonzero separating
test, it has no joint periodic clock and its law carries a whole in the sense of
`QuantumClassical`. The separating test is an independent hypothesis on the law. -/
theorem Hierarchy.unlocked_carriesWhole_of_separatingTest {m : ℕ} (h : Hierarchy m)
    {i j : Fin (m + 1)} (hirr : Irrational (h.frequency i / h.frequency j))
    (W : QuantumClassical.WholeLawHypothesis (Fin (m + 1))) :
    (¬ ∃ T, h.IsCommonPeriod T) ∧ QuantumClassical.CarriesWhole W.law :=
  ⟨(h.no_return_of_irrational_ratio hirr).2, QuantumClassical.carriesWhole_of_hypothesis W⟩

end Unification.Scale

set_option format.width 140

#print axioms Unification.Scale.resolvedDegrees_tendsto_atTop_iff
#print axioms Unification.Scale.resolvedDegrees_unbounded_iff
#print axioms Unification.Scale.resolvedDegrees_k41
#print axioms Unification.Scale.Hierarchy.rational_ratio_of_phase_eq
#print axioms Unification.Scale.Hierarchy.common_period_iff_rational_ratios
#print axioms Unification.Scale.Hierarchy.no_return_of_irrational_ratio
#print axioms Unification.Scale.Hierarchy.dense_pair_orbit
#print axioms Unification.Scale.Hierarchy.phase_readout_of_common_period
#print axioms Unification.Scale.Hierarchy.clocked_pair_entries_of_common_period
#print axioms Unification.Scale.Hierarchy.unlocked_loop_readouts
#print axioms Unification.Scale.Hierarchy.unlocked_carriesWhole_of_separatingTest

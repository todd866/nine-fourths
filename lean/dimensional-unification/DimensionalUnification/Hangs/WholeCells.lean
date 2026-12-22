import DimensionalUnification.Hangs.ChainWitness

/-!
# Area need only count registrations nearly

`Chain.Registers.area_counts` asks that area count what every crossing registers, exactly. If registrations come in whole
cells, that is impossible unless nothing crosses: a larger crossing along the same null direction has area growing as the square of
its size, through every real value (`exact_cells_force_vacuum`).

It is also more than is needed. Let the difference between area and count be a vanishing share of the area for large crossings
(`NearlyRegisters`). Rounding to whole cells is of this kind, and so is an error that grows with the edge of a patch.

* `einstein_iff_waste_vanishes`: then Einstein's equation holds, exactly, if and only if the heat wasted is a vanishing share too.
* `exists_nearly`: every solution of Einstein's equation in which area does not shrink has crossings of this kind, each registering a
  whole number of bits. So the weaker input loses no such solution.

The size of a crossing is the scale of `k`: flux and focusing are quadratic in it. That these formulas hold for crossings of every
size is part of `SpacetimeHorizonField`, where a horizon is local; it is the usual idealisation, and is assumed.
-/

namespace DimensionalUnification.WholeCells

open DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.S6 DimensionalUnification.Chain
open Matrix Filter Topology

noncomputable section

variable {M : Type*} {d : ℕ} {F : SpacetimeHorizonField M d}

theorem isNull_smul {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) : IsNull (t • k) :=
  ⟨by rw [minkowskiForm, symm_quad_smul]; exact mul_eq_zero_of_right _ hk.1, smul_ne_zero ht hk.2⟩

theorem deltaA_smul (x : M) {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    (F.horizon x).deltaA (t • k) = t ^ 2 * (F.horizon x).deltaA k := by
  rw [(F.horizon x).raychaudhuri_area _ (isNull_smul hk ht), (F.horizon x).raychaudhuri_area _ hk, symm_quad_smul]
  ring

theorem deltaQ_smul (x : M) {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    (F.horizon x).deltaQ (t • k) = t ^ 2 * (F.horizon x).deltaQ k := by
  rw [(F.horizon x).heat_flux _ (isNull_smul hk ht), (F.horizon x).heat_flux _ hk, symm_quad_smul]
  ring

/-- **Whole cells cannot be counted exactly.** If the area of every crossing were a whole number of cells, no area would change. -/
theorem exact_cells_force_vacuum {s : ℝ} (hs : 0 < s)
    (h : ∀ x k, IsNull k → ∃ N : ℕ, F.η * (F.horizon x).deltaA k = s * N) (x : M) (k : Fin d → ℝ) (hk : IsNull k) :
    (F.horizon x).deltaA k = 0 := by
  by_contra hne
  obtain ⟨N, hN⟩ := h x k hk
  have hN0 : (N : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hN
    exact hne ((mul_eq_zero.1 hN).resolve_left F.η_pos.ne')
  have hNp : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg N) hN0.symm
  have ht : √(1 / (2 * N) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  obtain ⟨K, hK⟩ := h x _ (isNull_smul hk ht)
  rw [deltaA_smul x hk ht, Real.sq_sqrt (by positivity), mul_left_comm, hN] at hK
  have : (2 * K : ℝ) = 1 := by
    field_simp at hK
    linarith
  have : 2 * K = 1 := by exact_mod_cast this
  omega

/-- The size of the `n`th crossing along one null direction. -/
def size (n : ℕ) : ℝ := n + 1

theorem size_ne (n : ℕ) : size n ≠ 0 := by unfold size; positivity

theorem size_sq_tendsto : Tendsto (fun n => size n ^ 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- **The weaker input.** The heat is the heat of clearing the record, and area counts what is registered up to a vanishing share of
the area. -/
structure NearlyRegisters (F : SpacetimeHorizonField M d) where
  crossing : ∀ x k, IsNull k → Crossing (horizonBath (F.horizon x))
  heat_eq : ∀ x k hk, (F.horizon x).deltaQ k = (crossing x k hk).clear.heat
  area_nearly : ∀ x k (hk : IsNull k), Tendsto (fun n =>
    (F.η * (F.horizon x).deltaA (size n • k) - (crossing x _ (isNull_smul hk (size_ne n))).registered) / size n ^ 2) atTop (𝓝 0)

/-- The core's input is a case of it. -/
def ofRegisters (R : Registers F) : NearlyRegisters F where
  crossing := R.crossing
  heat_eq := R.heat_eq
  area_nearly x k hk := tendsto_const_nhds.congr fun n => by
    rw [R.area_counts x _ (isNull_smul hk (size_ne n)), sub_self, zero_div]

/-- **Einstein's equation holds exactly if and only if the heat wasted is a vanishing share for large crossings.** -/
theorem NearlyRegisters.einstein_iff_waste_vanishes (R : NearlyRegisters F) (hd : 3 ≤ d) :
    (∀ x k (hk : IsNull k), Tendsto (fun n => (R.crossing x _ (isNull_smul hk (size_ne n))).waste / size n ^ 2) atTop (𝓝 0)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
          (8 * Real.pi * newtonG F.ħ F.η) • F.T x := by
  rw [← clausius_iff_einstein_standard hd F]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun hk => ?_
  -- the failure of the Clausius relation is quadratic in the size, so its share is constant
  have e : ∀ n, (F.horizon x).deltaQ k - (F.horizon x).TU * F.η * (F.horizon x).deltaA k =
      (R.crossing x _ (isNull_smul hk (size_ne n))).waste / size n ^ 2 - (F.horizon x).TU *
        ((F.η * (F.horizon x).deltaA (size n • k) - (R.crossing x _ (isNull_smul hk (size_ne n))).registered) / size n ^ 2) := by
    intro n
    have hn := size_ne n
    rw [Crossing.waste, ← R.heat_eq, deltaQ_smul x hk hn, deltaA_smul x hk hn]
    change _ = (_ - (F.horizon x).TU * _) / _ - _
    field_simp
    ring
  have hE := (R.area_nearly x k hk).const_mul (F.horizon x).TU
  rw [mul_zero] at hE
  constructor
  · intro hW
    have h := hW.sub hE
    rw [sub_zero] at h
    exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr e) h)
  · intro hC
    refine (hE.congr fun n => ?_)
    have := e n
    rw [hC, sub_self] at this
    linarith

/-- **Nothing is lost.** Every solution of Einstein's equation in which area does not shrink has such crossings, each registering a
whole number of bits. -/
theorem exists_nearly (hd : 3 ≤ d) (hA : ∀ x k, IsNull k → 0 ≤ (F.horizon x).deltaA k)
    (hE : ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
        (8 * Real.pi * newtonG F.ħ F.η) • F.T x) :
    ∃ R : NearlyRegisters F, ∀ x k hk, ∃ N : ℕ, (R.crossing x k hk).registered = N * Real.log 2 := by
  have hC := (clausius_iff_einstein_standard hd F).2 hE
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ x k, IsNull k → ∃ X : Crossing (horizonBath (F.horizon x)),
      X.clear.heat = (F.horizon x).deltaQ k ∧
        X.registered = ⌊F.η * (F.horizon x).deltaA k / Real.log 2⌋₊ * Real.log 2 := by
    intro x k hk
    have hle : (⌊F.η * (F.horizon x).deltaA k / Real.log 2⌋₊ : ℝ) * Real.log 2 ≤ F.η * (F.horizon x).deltaA k :=
      (le_div_iff₀ hl).1 (Nat.floor_le (div_nonneg (mul_nonneg F.η_pos.le (hA x k hk)) hl.le))
    obtain ⟨n, ψ, h, hn, hH⟩ := exists_registered
      (s := ⌊F.η * (F.horizon x).deltaA k / Real.log 2⌋₊ * Real.log 2) (by positivity)
    refine ⟨{ n := n, ψ := ψ, unit := h, blank := ⟨0, hn⟩
              clear := { initial := bornDist ψ h, final := ProbDist.pointMass ⟨0, hn⟩, heat := (F.horizon x).deltaQ k
                         second_law := ?_ }
              starts := rfl, ends := rfl }, rfl, hH⟩
    rw [shannonEntropy_pointMass, sub_zero, hH, hC x k hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (horizonBath (F.horizon x)).hkT.le
  choose X hQ hR using key
  refine ⟨⟨X, fun x k hk => (hQ x k hk).symm, fun x k hk => ?_⟩, fun x k hk => ⟨_, hR x k hk⟩⟩
  -- the rounding is less than one bit, whatever the size
  refine squeeze_zero (g := fun n => Real.log 2 / size n ^ 2) (fun n => ?_) (fun n => ?_)
    (size_sq_tendsto.const_div_atTop _)
  all_goals
    have hk' := isNull_smul hk (size_ne n)
    have h0 := div_nonneg (mul_nonneg F.η_pos.le (hA x _ hk')) hl.le
    have h1 := (le_div_iff₀ hl).1 (Nat.floor_le h0)
    have h2 := (div_lt_iff₀ hl).1 (Nat.lt_floor_add_one (F.η * (F.horizon x).deltaA (size n • k) / Real.log 2))
    rw [hR]
  · exact div_nonneg (sub_nonneg.2 h1) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end

end DimensionalUnification.WholeCells

#print axioms DimensionalUnification.WholeCells.exact_cells_force_vacuum
#print axioms DimensionalUnification.WholeCells.NearlyRegisters.einstein_iff_waste_vanishes
#print axioms DimensionalUnification.WholeCells.exists_nearly

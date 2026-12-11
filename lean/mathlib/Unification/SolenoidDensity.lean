import Unification.PrimeTorusBridges

/-!
# The wound line is dense in the 2-solenoid

The 2-adic solenoid of `PrimeTorusBridges` is a tower of circles, one to each integer level, and
level `k + 1` turns twice as fast as level `k`. Reading one time `t` on every level gives the
wound line, `PrimeTorusBridges.woundLine`. That file places the line in the tower but does not
prove how much of the tower a single line of time reaches. This file closes the question for
`p = 2`.

The vendored solenoid file identifies the tower with `(ℝ × ℤ_[2]) ⧸ ℤ`: a real time and a 2-adic
integer side by side, with the integers collapsed along the diagonal. In that picture the wound
line is the real axis, so what the line reaches is decided by how the ordinary integers sit inside
the 2-adic integers.

**THEOREM**. The integers are dense in the 2-adic integers (`denseRange_intCast_padicInt`). Every
2-adic integer has an ordinary integer within any positive distance (`exists_intCast_dist_lt`).

**THEOREM**. The wound line is dense in the 2-solenoid (`denseRange_woundLine`), and its closure
is the whole tower (`closure_range_woundLine`). The proof composes two things: the integers are
dense in the 2-adic integers, and collapsing the diagonal integers carries the real axis onto the
line. An integer in the 2-adic place is the same point of the tower as a shift of the real time
(`ofAdelicInt_intCast`).

**THEOREM**. Finitely many levels are reached exactly, and the whole tower only in the limit.
Levels `0` to `N` are all read off the one circle `ℝ / 2 ^ N ℤ`, which the line covers. For every
point `x` of the solenoid and every `N`
there is a time that agrees with `x` on levels `0` to `N` (`exists_twoTower_eq_zero_to`). In the
tower itself one time agrees with `x` on every level from `-N` up (`exists_twoTower_eq_of_neg_le`),
and on all levels `0, 1, 2, …` at once (`exists_twoTower_eq_of_zero_le`), because those levels
all read the bottom circle. Only the limit over all `N` reaches the whole tower.

**THEOREM**. The wound line is not the whole solenoid. A point of the tower is on the line exactly
when the 2-adic integer it comes from is an ordinary integer
(`mem_range_woundLine_iff_intCast`). The other 2-adic integers are nonempty: `-1/3` is one
(`negOneThird`, `negOneThird_ne_intCast`). So there is a point of the tower that no time reaches
(`exists_notMem_range_woundLine`), the line is not surjective (`not_surjective_woundLine`), and it
is dense and proper at once (`woundLine_dense_proper`).

**BRIDGE** (full solenoid). Over all primes at once the tower is `(ℝ × 𝔸_f) / ℚ`, the adeles with
the rationals collapsed along the diagonal. It is the Pontryagin dual of ℚ (Tate 1950), and the
real line is again dense in it. `AlignmentPoints` is the arithmetic side of that picture. Neither
that quotient nor its density is constructed here; only the one-prime case `p = 2` is.

**THESIS**. A one-dimensional time line, wound through a tower of nested clocks, comes as close
as you like to every state of the tower without ever exhausting it.

## REPORT

**THEOREM**. `DenseRange` of the integer cast into `ℤ_[2]`, with an integer within `ε` of any
2-adic integer for every `ε > 0`. `DenseRange` of `woundLine` and closure of its range `univ`.
For every `x` and `N`, some `t` has `twoTower t k = x k` for every level `k ≥ -N`; some `t` has
`twoTower t n = x n` for all `n : ℕ`, hence on levels `0` to `N` for any `N`. For `s : ℝ` and
`z : ℤ_[2]`, some `t` has `woundLine t = dyadicSolenoidEquivAdelicInt.symm [(s, z)]` exactly when
`z` is an integer. The 2-adic integer `negOneThird` satisfies `3 • negOneThird = -1` and is not
an integer, so it gives a point off the line, and the line is not surjective.

The proofs use `PadicInt.denseRange_intCast`, `Metric.denseRange_iff`, `Dense.prod`,
`DenseRange.dense_of_mapsTo`, `QuotientAddGroup.eq`, `QuotientAddGroup.mk_surjective`,
`mem_dyadicSolenoid_iff`, `dyadicSolenoidEquivAdelic_apply`,
`PrimeTorusBridges.dyadicSolenoidEquivAdelic_woundLine`, `Padic.norm_intCast_eq_one_iff`,
`PadicInt.ext` and `Int.cast_injective`.

The full adelic solenoid is **BRIDGE**. That the reading is a model for time is **THESIS**.
-/

namespace Unification.SolenoidDensity

open scoped Topology
open Dynamics

noncomputable section

/-- **THEOREM**. Equal real numbers give the same point of the unit circle. -/
private theorem coe_eq_of_eq {x y : ℝ} (h : x = y) :
    ((x : ℝ) : UnitAddCircle) = ((y : ℝ) : UnitAddCircle) := by rw [h]

/-! ### The integers are dense in the 2-adic integers -/

/-- **THEOREM**. The integers are dense in the 2-adic integers. -/
theorem denseRange_intCast_padicInt :
    DenseRange (fun m : ℤ => (m : ℤ_[2])) :=
  PadicInt.denseRange_intCast

/-- **THEOREM**. Every 2-adic integer has an ordinary integer within any positive distance. -/
theorem exists_intCast_dist_lt (z : ℤ_[2]) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℤ, dist z (m : ℤ_[2]) < ε :=
  (Metric.denseRange_iff.mp denseRange_intCast_padicInt) z ε hε

/-! ### The tower as `(ℝ × ℤ_[2]) ⧸ ℤ` -/

/-- **DEFINITION**. A real time and a 2-adic integer, read as a point of the solenoid: the
quotient map of the vendored identification `(ℝ × ℤ_[2]) ⧸ ℤ` with the tower. -/
def ofAdelicInt (p : ℝ × ℤ_[2]) : dyadicSolenoid :=
  dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk p)

/-- **THEOREM**. Every point of the solenoid is read off a real time and a 2-adic integer. -/
theorem surjective_ofAdelicInt : Function.Surjective ofAdelicInt :=
  dyadicSolenoidEquivAdelicInt.symm.surjective.comp QuotientAddGroup.mk_surjective

/-- **THEOREM**. The quotient map of the tower is continuous. -/
theorem continuous_ofAdelicInt : Continuous ofAdelicInt :=
  dyadicSolenoidEquivAdelicInt.symm.continuous.comp QuotientAddGroup.continuous_mk

/-- **THEOREM**. An integer in the 2-adic place is a shift of the real time: `[(s, m)]` is
`[(s - m, 0)]`. -/
theorem quot_mk_intCast (s : ℝ) (m : ℤ) :
    (QuotientAddGroup.mk (s, (m : ℤ_[2])) : (ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) =
      QuotientAddGroup.mk (s - m, 0) := by
  rw [QuotientAddGroup.eq]
  refine ⟨-m, ?_⟩
  ext <;> simp [intDyadicDiagHom_apply] ; ring

/-- **THEOREM**. In the picture `(ℝ × ℤ_[2]) ⧸ ℤ` the wound line is the real axis: applying the
identification to a point of the line gives the class of `(t, 0)`. -/
theorem dyadicSolenoidEquivAdelicInt_woundLine (t : ℝ) :
    dyadicSolenoidEquivAdelicInt (PrimeTorusBridges.woundLine t) =
      QuotientAddGroup.mk (t, 0) := by
  apply adelicIntEquivAdelic.toAddEquiv.injective
  show adelicIntEquivAdelic (dyadicSolenoidEquivAdelicInt (PrimeTorusBridges.woundLine t)) = _
  rw [← dyadicSolenoidEquivAdelic_apply,
    PrimeTorusBridges.dyadicSolenoidEquivAdelic_woundLine]
  rfl

/-- **THEOREM**. A point of the real axis is on the wound line: the class of `(t, 0)` is the
point the line reaches at time `t`. -/
theorem dyadicSolenoidEquivAdelicInt_symm_mk_zero (t : ℝ) :
    dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (t, 0)) =
      PrimeTorusBridges.woundLine t := by
  rw [← dyadicSolenoidEquivAdelicInt_woundLine, ContinuousAddEquiv.symm_apply_apply]

/-- **THEOREM**. A point of the real axis is on the wound line. -/
theorem ofAdelicInt_zero (t : ℝ) : ofAdelicInt (t, 0) = PrimeTorusBridges.woundLine t :=
  dyadicSolenoidEquivAdelicInt_symm_mk_zero t

/-- **THEOREM**. An integer in the 2-adic place is the same point of the tower as a shift of the
real time. -/
theorem ofAdelicInt_intCast (s : ℝ) (m : ℤ) :
    ofAdelicInt (s, (m : ℤ_[2])) = PrimeTorusBridges.woundLine (s - m) := by
  show dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (s, (m : ℤ_[2]))) = _
  rw [quot_mk_intCast, dyadicSolenoidEquivAdelicInt_symm_mk_zero]

/-- **THEOREM**. A point of the tower is on the wound line exactly when the 2-adic integer it
comes from is an ordinary integer. -/
theorem mem_range_woundLine_iff_intCast (s : ℝ) (z : ℤ_[2]) :
    (∃ t : ℝ, PrimeTorusBridges.woundLine t = ofAdelicInt (s, z)) ↔ ∃ m : ℤ, z = m := by
  constructor
  · rintro ⟨t, ht⟩
    have h : dyadicSolenoidEquivAdelicInt (PrimeTorusBridges.woundLine t) =
        QuotientAddGroup.mk (s, z) :=
      (congrArg dyadicSolenoidEquivAdelicInt ht).trans
        (dyadicSolenoidEquivAdelicInt.apply_symm_apply _)
    rw [dyadicSolenoidEquivAdelicInt_woundLine, QuotientAddGroup.eq] at h
    rcases h with ⟨m, hm⟩
    exact ⟨m, by simpa using (congrArg Prod.snd hm).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨s - m, (ofAdelicInt_intCast s m).symm⟩

/-! ### The wound line is dense in the solenoid -/

/-- **THEOREM**. The wound line is dense in the 2-solenoid: its points come arbitrarily close to
every point of the tower. -/
theorem denseRange_woundLine : DenseRange PrimeTorusBridges.woundLine := by
  have hint : Dense (Set.range (Int.cast : ℤ → ℤ_[2])) := denseRange_intCast_padicInt
  have hprod : Dense ((Set.univ : Set ℝ) ×ˢ Set.range (Int.cast : ℤ → ℤ_[2])) :=
    dense_univ.prod hint
  have hmaps : Set.MapsTo ofAdelicInt
      ((Set.univ : Set ℝ) ×ˢ Set.range (Int.cast : ℤ → ℤ_[2]))
      (Set.range PrimeTorusBridges.woundLine) := by
    rintro ⟨s, z⟩ ⟨-, m, rfl⟩
    exact ⟨s - m, (ofAdelicInt_intCast s m).symm⟩
  exact surjective_ofAdelicInt.denseRange.dense_of_mapsTo continuous_ofAdelicInt hprod hmaps

/-- **THEOREM**. The closure of the wound line is the whole solenoid. -/
theorem closure_range_woundLine :
    closure (Set.range PrimeTorusBridges.woundLine) = Set.univ :=
  denseRange_woundLine.closure_range

/-- **THEOREM**. The tower is the inverse limit of its circles: `n` levels up from level `k`, a
point reads `2 ^ n` times its reading at level `k`. -/
private theorem solenoid_coord_add_nat (x : dyadicSolenoid) (n : ℕ) (k : ℤ) :
    x.1 (k + n) = (2 ^ n : ℕ) • x.1 k := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep : x.1 (k + (n + 1 : ℕ)) = 2 • x.1 (k + n) := by
        have h := (mem_dyadicSolenoid_iff.mp x.2) (k + n)
        rwa [show k + n + 1 = k + (n + 1 : ℕ) by
          exact_mod_cast (show k + n + 1 = k + (n + 1) by omega)] at h
      rw [hstep, ih, pow_succ, mul_smul, ← mul_smul, ← mul_smul, mul_comm]

/-- **THEOREM**. Finitely many levels are one circle, and the line covers it exactly. For every
point of the solenoid and every `N`, some time agrees with the point on every level from `-N` up:
levels `-N` to `N` are all read off the one circle `ℝ / 2 ^ N ℤ`. -/
theorem exists_twoTower_eq_of_neg_le (N : ℕ) (x : dyadicSolenoid) :
    ∃ t : ℝ, ∀ k : ℤ, -(N : ℤ) ≤ k → PrimeTorusBridges.twoTower t k = x.1 k := by
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x.1 (-(N : ℤ)))
  refine ⟨s * (2 : ℝ) ^ N, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(N : ℤ) + n := ⟨(k + N).toNat, by omega⟩
  rw [solenoid_coord_add_nat x n (-(N : ℤ)), ← hs, PrimeTorusBridges.twoTower_apply,
    ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  refine coe_eq_of_eq ?_
  have hpow : (2 : ℝ) ^ (-(N : ℤ) + n) * (2 : ℝ) ^ N = (2 : ℝ) ^ (n : ℕ) := by
    rw [← zpow_natCast (2 : ℝ) N, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show -(N : ℤ) + n + (N : ℤ) = (n : ℤ) by omega, zpow_natCast]
  rw [mul_assoc, mul_comm ((2 : ℝ) ^ N), hpow, mul_comm, Nat.cast_pow, Nat.cast_ofNat]

/-- **THEOREM**. Every point of the solenoid agrees with some time on all levels `0, 1, 2, …` at
once, because those levels all read the bottom circle. -/
theorem exists_twoTower_eq_of_zero_le (x : dyadicSolenoid) :
    ∃ t : ℝ, ∀ n : ℕ, PrimeTorusBridges.twoTower t (n : ℤ) = x.1 (n : ℤ) := by
  obtain ⟨t, ht⟩ := exists_twoTower_eq_of_neg_le 0 x
  exact ⟨t, fun n => ht n (by exact_mod_cast Nat.cast_nonneg n)⟩

/-- **THEOREM**. Finitely many levels are reached exactly: for every `N` and every point of the
solenoid, some time agrees with it on levels `0` to `N`. -/
theorem exists_twoTower_eq_zero_to (N : ℕ) (x : dyadicSolenoid) :
    ∃ t : ℝ, ∀ n ∈ Finset.Icc 0 N, PrimeTorusBridges.twoTower t (n : ℤ) = x.1 (n : ℤ) := by
  obtain ⟨t, ht⟩ := exists_twoTower_eq_of_zero_le x
  exact ⟨t, fun n _ => ht n⟩

/-! ### The line is not the whole tower -/

/-- **DEFINITION**. The 2-adic integer `-1/3`. -/
noncomputable def negOneThird : ℤ_[2] :=
  ⟨-(3 : ℚ_[2])⁻¹, by
    show ‖-(3 : ℚ_[2])⁻¹‖ ≤ 1
    have h3 : ‖(3 : ℚ_[2])‖ = 1 :=
      Padic.norm_intCast_eq_one_iff.mpr (Int.isCoprime_iff_gcd_eq_one.mpr rfl)
    rw [norm_neg, norm_inv, h3, inv_one]⟩

/-- **THEOREM**. `negOneThird` is `-1/3` in `ℚ_[2]`. -/
theorem coe_negOneThird : (negOneThird : ℚ_[2]) = -(3 : ℚ_[2])⁻¹ := rfl

/-- **THEOREM**. `negOneThird` is `-1/3`: three times it is minus one. -/
theorem three_nsmul_negOneThird : 3 • negOneThird = (-1 : ℤ_[2]) := by
  apply PadicInt.ext
  show (3 : ℚ_[2]) * (negOneThird : ℚ_[2]) = (-1 : ℚ_[2])
  rw [coe_negOneThird, mul_neg, mul_inv_cancel₀ (by norm_num)]

/-- **THEOREM**. `-1/3` is not an ordinary integer. -/
theorem negOneThird_ne_intCast (m : ℤ) : negOneThird ≠ (m : ℤ_[2]) := by
  intro h
  have h3 := congrArg (fun z : ℤ_[2] => 3 • z) h
  rw [three_nsmul_negOneThird, nsmul_eq_mul] at h3
  push_cast at h3
  have hm : (-1 : ℤ) = 3 * m := by
    apply Int.cast_injective (α := ℤ_[2])
    simpa using h3
  omega

/-- **THEOREM**. No time reaches the point of the tower that `-1/3` gives. -/
theorem woundLine_ne_ofAdelicInt_negOneThird (s t : ℝ) :
    PrimeTorusBridges.woundLine t ≠ ofAdelicInt (s, negOneThird) := by
  intro h
  obtain ⟨m, hm⟩ := (mem_range_woundLine_iff_intCast s negOneThird).mp ⟨t, h⟩
  exact negOneThird_ne_intCast m hm

/-- **THEOREM**. Some point of the solenoid lies off the wound line. -/
theorem exists_notMem_range_woundLine :
    ∃ x : dyadicSolenoid, ∀ t : ℝ, PrimeTorusBridges.woundLine t ≠ x :=
  ⟨ofAdelicInt (0, negOneThird), woundLine_ne_ofAdelicInt_negOneThird 0⟩

/-- **THEOREM**. The wound line is not the whole solenoid. -/
theorem not_surjective_woundLine : ¬ Function.Surjective PrimeTorusBridges.woundLine := by
  obtain ⟨x, hx⟩ := exists_notMem_range_woundLine
  intro h
  obtain ⟨t, rfl⟩ := h x
  exact hx t rfl

/-- **THEOREM**. The range of the wound line is not the whole solenoid. -/
theorem range_woundLine_ne_univ : Set.range PrimeTorusBridges.woundLine ≠ Set.univ := by
  obtain ⟨x, hx⟩ := exists_notMem_range_woundLine
  intro h
  obtain ⟨t, rfl⟩ := Set.eq_univ_iff_forall.mp h x
  exact hx t rfl

/-- **THEOREM**. The wound line is dense in the 2-solenoid and proper: it comes as close as you
like to every state of the tower and still leaves states out. -/
theorem woundLine_dense_proper :
    DenseRange PrimeTorusBridges.woundLine ∧ Set.range PrimeTorusBridges.woundLine ≠ Set.univ :=
  ⟨denseRange_woundLine, range_woundLine_ne_univ⟩

end

#print axioms coe_eq_of_eq
#print axioms denseRange_intCast_padicInt
#print axioms exists_intCast_dist_lt
#print axioms surjective_ofAdelicInt
#print axioms continuous_ofAdelicInt
#print axioms quot_mk_intCast
#print axioms dyadicSolenoidEquivAdelicInt_woundLine
#print axioms dyadicSolenoidEquivAdelicInt_symm_mk_zero
#print axioms ofAdelicInt_zero
#print axioms ofAdelicInt_intCast
#print axioms mem_range_woundLine_iff_intCast
#print axioms denseRange_woundLine
#print axioms closure_range_woundLine
#print axioms solenoid_coord_add_nat
#print axioms exists_twoTower_eq_of_neg_le
#print axioms exists_twoTower_eq_of_zero_le
#print axioms exists_twoTower_eq_zero_to
#print axioms coe_negOneThird
#print axioms three_nsmul_negOneThird
#print axioms negOneThird_ne_intCast
#print axioms woundLine_ne_ofAdelicInt_negOneThird
#print axioms exists_notMem_range_woundLine
#print axioms not_surjective_woundLine
#print axioms range_woundLine_ne_univ
#print axioms woundLine_dense_proper

end Unification.SolenoidDensity

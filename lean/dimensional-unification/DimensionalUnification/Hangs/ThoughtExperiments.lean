import DimensionalUnification.Hangs.RecordCone

/-!
# Thought experiments before 1950: the system and the record

Each puzzle below appears when something true of the system is read as something true of a record, or the reverse. Each theorem
says which of the two a statement belongs to. The list, with what is not covered, is in `docs/THOUGHT_EXPERIMENTS.md`.

* **Relativity**, for the interval of `RecordCone`. Order is shared by every clock exactly for displacements inside the light
  cone (`simultaneous_iff`, `order_shared`). A count belongs to the path that made it (`twins`). The points behind a record have
  no identity of their own: the same coincidences are the same system up to relabelling (`same_coincidences_iff_relabel`).
* **Heat.** A record with finitely many readings and a law of its own runs both ways (`own_law_reversible`), and a finite system
  returns (`returns`). A one-way law of a record needs infinitely many readings, and then a reversible system can produce it
  (`one_way_law`). A demon gains what its records waste, with a minus sign (`gain_eq`), so Einstein's equation says that a demon
  at a horizon breaks even (`einstein_iff_demon_breaks_even`).
* **Quantum.** Fringes are what the record does not tell apart (`onScreen_eq`). Nothing done to one part, reading it included,
  changes the record of the other (`record_unmoved`). A pair can be certain as a whole in every basis while neither side's record
  holds anything (`pair_every_basis`, `pair_side`). All later readers of one record agree, with the same weights (`reader_weight`,
  `readers_agree`).

No theorem here says which of the possible readings is written.
-/

namespace DimensionalUnification.ThoughtExperiments

open DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.S6
open DimensionalUnification.RecordCone DimensionalUnification.Chain
open Matrix Finset
open scoped ComplexConjugate

noncomputable section

/-! ## 1. Relativity: the interval belongs to the system, the order to a clock -/

section Relativity

variable {m : ℕ}

/-- The interval of a displacement, for a synchronised record in ticks. -/
def interval (v : Fin (m + 1) → ℝ) : ℝ := quad (minkowskiMatrix (m + 1)) v

/-- A clock: a displacement inside the cone, counting upward. -/
def IsClock (u : Fin (m + 1) → ℝ) : Prop := interval u < 0 ∧ 0 < u 0

/-- What the clock `u` reads for the displacement `v`: positive when it puts the end after the start. -/
def reads (u v : Fin (m + 1) → ℝ) : ℝ := u 0 * v 0 - ∑ i : Fin m, u i.succ * v i.succ

/-- The count along a displacement. -/
def elapsed (v : Fin (m + 1) → ℝ) : ℝ := √(-interval v)

theorem interval_apply (v : Fin (m + 1) → ℝ) : interval v = ∑ i : Fin m, v i.succ ^ 2 - v 0 ^ 2 := by
  simp only [interval, quad, minkowskiMatrix, mulVec_diagonal, dotProduct, Fin.sum_univ_succ]
  simp [pow_two]
  ring

private theorem cauchy (u v : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, u i.succ * v i.succ) ^ 2 ≤ (∑ i : Fin m, u i.succ ^ 2) * ∑ i : Fin m, v i.succ ^ 2 :=
  sum_mul_sq_le_sq_mul_sq _ _ _

/-- Inside or on the cone, every clock gives the same order. -/
theorem order_shared {v : Fin (m + 1) → ℝ} (hv : interval v ≤ 0) (h0 : 0 < v 0) {u : Fin (m + 1) → ℝ} (hu : IsClock u) :
    0 < reads u v := by
  obtain ⟨hu1, hu0⟩ := hu
  rw [interval_apply] at hv hu1
  have hc := cauchy u v
  have hU : 0 ≤ ∑ i : Fin m, u i.succ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hlt : (∑ i : Fin m, u i.succ * v i.succ) ^ 2 < (u 0 * v 0) ^ 2 := by
    have : 0 < v 0 ^ 2 := by positivity
    rw [mul_pow]
    nlinarith
  exact sub_pos.2 (lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt)

/-- **The train (1905).** Some clock calls two different events simultaneous exactly when their displacement lies outside the
cone. Simultaneity is a clock's; the interval is not. -/
theorem simultaneous_iff {v : Fin (m + 1) → ℝ} (hv : v ≠ 0) : (∃ u, IsClock u ∧ reads u v = 0) ↔ 0 < interval v := by
  constructor
  · rintro ⟨u, hu, h⟩
    by_contra hn
    rw [not_lt] at hn
    rcases lt_trichotomy (v 0) 0 with h0 | h0 | h0
    · have := order_shared (v := -v) (by simpa [interval_apply] using hn) (by simpa using h0) hu
      simp only [reads, Pi.neg_apply, mul_neg, sum_neg_distrib] at this h
      linarith
    · apply hv
      rw [interval_apply, h0] at hn
      have hs : ∑ i : Fin m, v i.succ ^ 2 = 0 := le_antisymm (by simpa using hn) (sum_nonneg fun _ _ => sq_nonneg _)
      funext i
      refine Fin.cases h0 (fun j => ?_) i
      exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hs j (mem_univ _))
    · exact (order_shared hn h0 hu).ne' h
  · intro h
    rw [interval_apply] at h
    set X := ∑ i : Fin m, v i.succ ^ 2 with hX
    have hXp : 0 < X := by nlinarith [sq_nonneg (v 0)]
    refine ⟨Fin.cons X fun i => v 0 * v i.succ, ⟨?_, by simpa using hXp⟩, ?_⟩
    · rw [interval_apply]
      simp only [Fin.cons_succ, Fin.cons_zero, mul_pow, ← mul_sum, ← hX]
      nlinarith
    · simp only [reads, Fin.cons_succ, Fin.cons_zero, mul_assoc, ← mul_sum, ← pow_two, ← hX]
      ring

private theorem gram (v w : Fin (m + 1) → ℝ) :
    v 0 ^ 2 * (reads v w ^ 2 - interval v * interval w) =
      (∑ i : Fin m, (w 0 * v i.succ - v 0 * w i.succ) ^ 2) * (-interval v) +
        (w 0 * ∑ i : Fin m, v i.succ ^ 2 - v 0 * ∑ i : Fin m, v i.succ * w i.succ) ^ 2 := by
  have e : ∑ i : Fin m, (w 0 * v i.succ - v 0 * w i.succ) ^ 2 = w 0 ^ 2 * ∑ i : Fin m, v i.succ ^ 2 -
      2 * (v 0 * w 0) * ∑ i : Fin m, v i.succ * w i.succ + v 0 ^ 2 * ∑ i : Fin m, w i.succ ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, interval_apply, interval_apply, reads]
  ring

private theorem interval_add (v w : Fin (m + 1) → ℝ) : interval (v + w) = interval v + interval w - 2 * reads v w := by
  simp only [interval_apply, reads, Pi.add_apply, add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

/-- **The twins (1911).** The count along a bent path is less than the count along the straight one between the same two
meetings, and equal only when the path is not bent. A count belongs to its path; the two meetings are what is shared. -/
theorem twins {v w : Fin (m + 1) → ℝ} (hv : IsClock v) (hw : IsClock w) :
    elapsed v + elapsed w ≤ elapsed (v + w) ∧
      (elapsed v + elapsed w = elapsed (v + w) ↔ ∀ i : Fin m, w 0 * v i.succ = v 0 * w i.succ) := by
  have hr := order_shared hw.1.le hw.2 hv
  have ha : 0 < -interval v := neg_pos.2 hv.1
  have hb : 0 < -interval w := neg_pos.2 hw.1
  have g := gram v w
  have hv0 : 0 < v 0 ^ 2 := pow_pos hv.2 2
  set D := ∑ i : Fin m, (w 0 * v i.succ - v 0 * w i.succ) ^ 2 with hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have hab : (elapsed v * elapsed w) ^ 2 = interval v * interval w := by
    rw [mul_pow, elapsed, elapsed, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]; ring
  have hp : 0 ≤ elapsed v * elapsed w := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hle : elapsed v * elapsed w ≤ reads v w := by
    refine le_of_sq_le_sq ?_ hr.le
    rw [hab]
    have : 0 ≤ v 0 ^ 2 * (reads v w ^ 2 - interval v * interval w) := by rw [g]; positivity
    linarith [nonneg_of_mul_nonneg_right this hv0]
  have hsq : (elapsed v + elapsed w) ^ 2 = -interval (v + w) - 2 * (reads v w - elapsed v * elapsed w) := by
    rw [interval_add, add_sq, elapsed, elapsed, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]; ring
  have hs0 : 0 ≤ elapsed v + elapsed w := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨Real.le_sqrt_of_sq_le (by rw [hsq]; linarith), ?_⟩
  have hsum : 0 ≤ -interval (v + w) := by nlinarith [sq_nonneg (elapsed v + elapsed w)]
  have h1 : elapsed v + elapsed w = elapsed (v + w) ↔ elapsed v * elapsed w = reads v w := by
    have he : elapsed (v + w) ^ 2 = -interval (v + w) := Real.sq_sqrt hsum
    rw [← sq_eq_sq₀ hs0 (show 0 ≤ elapsed (v + w) from Real.sqrt_nonneg _), hsq, he]
    constructor <;> intro h <;> linarith
  have h2 : D = 0 ↔ ∀ i : Fin m, w 0 * v i.succ = v 0 * w i.succ := by
    rw [hD, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp [sub_eq_zero]
  rw [h1, ← h2, ← sq_eq_sq₀ hp hr.le, hab]
  constructor
  · intro h
    rw [← h, sub_self, mul_zero] at g
    nlinarith [sq_nonneg (w 0 * ∑ i : Fin m, v i.succ ^ 2 - v 0 * ∑ i : Fin m, v i.succ * w i.succ), mul_nonneg hD0 ha.le]
  · intro h
    have hpar := h2.1 h
    have e : w 0 * ∑ i : Fin m, v i.succ ^ 2 - v 0 * ∑ i : Fin m, v i.succ * w i.succ = 0 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_eq_zero fun i _ => by linear_combination v i.succ * hpar i
    rw [h, e] at g
    have := (mul_eq_zero.1 (g.trans (by ring))).resolve_left hv0.ne'
    linarith

end Relativity

/-- **The hole (1913–15).** Two systems give the same coincidences, each as often, exactly when they are the same system with
its points relabelled. What is recorded never says which point is which. -/
theorem same_coincidences_iff_relabel {W W' A : Type*} [Fintype W] [Fintype W'] [DecidableEq A] (r : W → A) (r' : W' → A) :
    (∀ a, (univ.filter (r · = a)).card = (univ.filter (r' · = a)).card) ↔ ∃ σ : W ≃ W', ∀ w, r' (σ w) = r w := by
  constructor
  · intro h
    have e : ∀ a, Nonempty ({w // r w = a} ≃ {w // r' w = a}) := fun a =>
      ⟨Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using h a)⟩
    exact ⟨Equiv.ofFiberEquiv fun a => (e a).some, fun w => Equiv.ofFiberEquiv_map _ w⟩
  · rintro ⟨σ, h⟩ a
    exact card_bij (fun w _ => σ w) (fun w hw => by simpa [h] using hw) (fun _ _ _ _ e => σ.injective e)
      fun w hw => ⟨σ.symm w, by simpa [← h] using hw, by simp⟩

/-! ## 2. Heat: the reversible law belongs to the system, the one-way law to the record -/

/-- **Loschmidt (1876).** Let a record of a reversible system have finitely many readings and a law `τ` of its own. Then `τ` runs
both ways too. -/
theorem own_law_reversible {W A : Type*} (U : W ≃ W) (r : W → A) (hr : (Set.range r).Finite) (τ : A → A)
    (h : ∀ w, r (U w) = τ (r w)) : Set.InjOn τ (Set.range r) := by
  have himg : τ '' Set.range r = Set.range r := by
    ext a
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨U w, h w⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨U.symm w, rfl⟩, by rw [← h, U.apply_symm_apply]⟩
  exact Set.injOn_of_ncard_image_eq (by rw [himg]) hr

/-- A record can have a one-way law of its own while the system behind it is reversible. By `own_law_reversible` it then has
infinitely many readings. -/
theorem one_way_law : ∃ (U : (ℤ → Bool) ≃ (ℤ → Bool)) (r : (ℤ → Bool) → ℕ → Bool) (τ : (ℕ → Bool) → ℕ → Bool),
    Function.Surjective r ∧ (∀ w, r (U w) = τ (r w)) ∧ ¬ Function.Injective τ := by
  refine ⟨(Equiv.addRight (1 : ℤ)).symm.arrowCongr (Equiv.refl _), fun w n => w n, fun a n => a (n + 1), ?_, ?_, ?_⟩
  · exact fun a => ⟨fun z => a z.toNat, by simp⟩
  · intro w
    funext n
    simp [Equiv.arrowCongr]
  · intro hi
    have := congrFun (@hi (fun _ => false) (fun n => decide (n = 0)) (by funext n; simp)) 0
    simp at this

/-- **Zermelo (1896).** A finite reversible system returns, and every record of it returns with it. -/
theorem returns {W A : Type*} [Finite W] (U : Equiv.Perm W) (r : W → A) : ∃ N > 0, ∀ w, r ((U ^ N) w) = r w :=
  ⟨orderOf U, orderOf_pos U, fun w => by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩

section Demon

variable {bath : ThermalBath} (X : Crossing bath)

/-- What a demon keeps: the work that its record is worth at best, taken to be `kT` times the entropy registered, less the heat
of clearing the record. -/
def gain : ℝ := bath.kT * X.registered - X.clear.heat

/-- **Maxwell's demon (1867).** Its best gain is the waste of its record, with a minus sign. -/
theorem gain_eq : gain X = -X.waste := by simp [gain, Crossing.waste]

theorem gain_nonpos : gain X ≤ 0 := by rw [gain_eq]; exact neg_nonpos.2 X.waste_nonneg

/-- **Szilard (1929).** Clearing a record of `n` equally likely readings costs at least `kT ln n`: for one bit, `kT ln 2`. -/
theorem szilard (h : ∀ i, Complex.normSq (X.ψ i) = 1 / X.n) : bath.kT * Real.log X.n ≤ X.clear.heat := by
  have hn : (X.n : ℝ) ≠ 0 := by
    have := X.blank.pos
    positivity
  have e : X.registered = Real.log X.n := by
    simp only [Crossing.registered, shannonEntropy, bornDist, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_div, Real.log_inv]
    field_simp
  have := X.waste_nonneg
  rw [Crossing.waste, e] at this
  linarith

/-- **The core theorem, said with the demon.** Einstein's equation holds exactly when a demon at every horizon breaks even. -/
theorem einstein_iff_demon_breaks_even {M : Type*} {d : ℕ} {F : SpacetimeHorizonField M d} (R : Registers F) (hd : 3 ≤ d) :
    (∀ x k hk, gain (R.crossing x k hk) = 0) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
          (8 * Real.pi * newtonG F.ħ F.η) • F.T x := by
  simp only [gain_eq, neg_eq_zero]
  exact R.einstein_iff_nothing_wasted hd

end Demon

/-! ## 3. Quantum: amplitudes belong to the whole, weights to a record -/

section Quantum

variable {Ω K S : Type*} [Fintype Ω] [Fintype K]

/-- The weight at the point `x` of a screen. Path `i` has amplitude `u i` there and leaves the record in the state `R i`. -/
def onScreen (u : Ω → ℂ) (R : Ω → K → ℂ) : ℝ := ∑ k, Complex.normSq (∑ i, u i * R i k)

/-- How far the record fails to tell path `i` from path `j`. -/
def overlap (R : Ω → K → ℂ) (i j : Ω) : ℂ := ∑ k, R i k * conj (R j k)

/-- **Two slits, the recoiling slit, the microscope (1927).** Two paths interfere by exactly as much as the record fails to tell
them apart. -/
theorem onScreen_eq (u : Ω → ℂ) (R : Ω → K → ℂ) :
    (onScreen u R : ℂ) = ∑ i, ∑ j, u i * conj (u j) * overlap R i j := by
  simp only [onScreen, overlap, Complex.ofReal_sum, ← Complex.mul_conj, map_sum, map_mul, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- No record of the path: amplitudes add. -/
theorem unrecorded_adds_amplitudes (u : Ω → ℂ) {R : Ω → K → ℂ} (h : ∀ i j, overlap R i j = 1) :
    onScreen u R = Complex.normSq (∑ i, u i) := by
  have := onScreen_eq u R
  simp only [h, mul_one, ← sum_mul_sum, ← map_sum, Complex.mul_conj] at this
  exact_mod_cast this

/-- A full record of the path: weights add. -/
theorem recorded_adds_weights [DecidableEq Ω] (u : Ω → ℂ) {R : Ω → K → ℂ} (h : ∀ i j, overlap R i j = if i = j then 1 else 0) :
    onScreen u R = ∑ i, Complex.normSq (u i) := by
  have := onScreen_eq u R
  simp only [h, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, Complex.mul_conj] at this
  exact_mod_cast this

variable {A A' B : Type*} [Fintype A] [Fintype A'] [Fintype B]

/-- The record held by the second part of a whole in the state `Ψ`. -/
def side (Ψ : A × B → ℂ) : Matrix B B ℂ := fun b b' => ∑ a, Ψ (a, b) * conj (Ψ (a, b'))

/-- Do `U` to the first part. -/
def act (U : Matrix A' A ℂ) (Ψ : A × B → ℂ) : A' × B → ℂ := fun x => ∑ a, U x.1 a * Ψ (a, x.2)

omit [Fintype B] in
/-- **Nothing reversible done to one part changes the record of the other.** `U` may be any isometry. The copy of the core is one
(`copy_isometry`), so this includes reading the first part. -/
theorem record_unmoved [DecidableEq A] {U : Matrix A' A ℂ} (hU : Uᴴ * U = 1) (Ψ : A × B → ℂ) : side (act U Ψ) = side Ψ := by
  have key : ∀ a a', ∑ x, U x a * conj (U x a') = if a' = a then 1 else 0 := by
    intro a a'
    have := congrFun (congrFun hU a') a
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    exact sum_congr rfl fun x _ => by rw [conjTranspose_apply, mul_comm]; rfl
  ext b b'
  simp only [side, act, map_sum, map_mul, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  calc ∑ a', ∑ x, U x a * Ψ (a, b) * (conj (U x a') * conj (Ψ (a', b')))
      = ∑ a', (∑ x, U x a * conj (U x a')) * (Ψ (a, b) * conj (Ψ (a', b'))) := by
        refine sum_congr rfl fun a' _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun x _ => by ring
    _ = Ψ (a, b) * conj (Ψ (a, b')) := by simp [key]

/-- The pair of Einstein, Podolsky and Rosen, with `n` readings a side. -/
def pair (n : ℕ) : Fin n × Fin n → ℂ := fun x => if x.1 = x.2 then ((√n : ℝ) : ℂ)⁻¹ else 0

/-- **Einstein, Podolsky, Rosen (1935), the record.** Neither side's record holds anything: every reading has weight `1/n`, with
no coherence. -/
theorem pair_side (n : ℕ) : side (pair n) = ((n : ℂ)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hs : ((√n : ℝ) : ℂ)⁻¹ * ((√n : ℝ) : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  ext b b'
  rw [side, Matrix.smul_apply, Matrix.one_apply, sum_eq_single b (fun a _ h => by simp [pair, h]) (by simp)]
  by_cases h : b = b'
  · subst h; simp [pair, hs]
  · simp [pair, h]

/-- **Einstein, Podolsky, Rosen (1935), the whole.** Turn one side by any unitary `V` and the other by its conjugate: the pair is
unchanged. So the two readings agree with certainty in every basis, and the certainty is the pair's. -/
theorem pair_every_basis {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : V * Vᴴ = 1) (x : Fin n × Fin n) :
    ∑ i, ∑ j, V x.1 i * conj (V x.2 j) * pair n (i, j) = pair n x := by
  have h := congrFun (congrFun hV x.1) x.2
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [pair, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, ← sum_mul]
  have e : ∑ i, V x.1 i * conj (V x.2 i) = if x.1 = x.2 then 1 else 0 := h
  rw [e, ite_mul, one_mul, zero_mul]

variable [DecidableEq Ω]

/-- The state of a system and `N` readers, each having copied the reading before: the counter, the cat, the friend, and so on. -/
def readers (ψ : Ω → ℂ) (N : ℕ) : (Fin (N + 1) → Ω) → ℂ := fun x => if ∀ k, x k = x 0 then ψ (x 0) else 0

/-- **Von Neumann's chain (1932) and Schrödinger's cat (1935).** Every reader's record has the same Born weights, wherever along
the chain it stands. -/
theorem reader_weight (ψ : Ω → ℂ) (N : ℕ) (k : Fin (N + 1)) (a : Ω) :
    ∑ x ∈ univ.filter (fun x : Fin (N + 1) → Ω => x k = a), Complex.normSq (readers ψ N x) = Complex.normSq (ψ a) := by
  rw [sum_eq_single (fun _ => a)]
  · simp [readers]
  · intro x hx hne
    have hk : x k = a := (mem_filter.1 hx).2
    have : ¬ ∀ j, x j = x 0 := fun h => hne (by funext j; rw [h j, ← h k, hk])
    simp [readers, this]
  · simp

omit [Fintype Ω] in
/-- Any two readers agree: a disagreement has no weight. -/
theorem readers_agree (ψ : Ω → ℂ) {N : ℕ} {x : Fin (N + 1) → Ω} {j k : Fin (N + 1)} (h : x j ≠ x k) : readers ψ N x = 0 := by
  have : ¬ ∀ i, x i = x 0 := fun e => h ((e j).trans (e k).symm)
  simp [readers, this]

end Quantum

end

end DimensionalUnification.ThoughtExperiments

#print axioms DimensionalUnification.ThoughtExperiments.order_shared
#print axioms DimensionalUnification.ThoughtExperiments.simultaneous_iff
#print axioms DimensionalUnification.ThoughtExperiments.twins
#print axioms DimensionalUnification.ThoughtExperiments.same_coincidences_iff_relabel
#print axioms DimensionalUnification.ThoughtExperiments.own_law_reversible
#print axioms DimensionalUnification.ThoughtExperiments.one_way_law
#print axioms DimensionalUnification.ThoughtExperiments.returns
#print axioms DimensionalUnification.ThoughtExperiments.szilard
#print axioms DimensionalUnification.ThoughtExperiments.einstein_iff_demon_breaks_even
#print axioms DimensionalUnification.ThoughtExperiments.onScreen_eq
#print axioms DimensionalUnification.ThoughtExperiments.record_unmoved
#print axioms DimensionalUnification.ThoughtExperiments.pair_side
#print axioms DimensionalUnification.ThoughtExperiments.pair_every_basis
#print axioms DimensionalUnification.ThoughtExperiments.reader_weight
#print axioms DimensionalUnification.ThoughtExperiments.readers_agree

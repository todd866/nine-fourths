import Unification.RegistrationHeat.ExchangeSpace

/-!
# The horizon as the measurement of exchange

DOCSTRING-PLACEHOLDER
-/

namespace Unification.RegistrationCore.HorizonCollapse

open TimeFromReversibleWhole LightSubstrate ExchangeSpace

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## 1. One-way exchange is a registration -/

section OneWay

variable {Omega R : Type*}

/-- **THEOREM** (nothing is lost from the whole). If the whole's step is injective, two states
that a one-way step merges for the cut are still distinct in the whole after it: they differ only
beyond the cut. -/
theorem oneWay_kept_by_whole {T : Omega → Omega} (hT : Function.Injective T) {π : Omega → R}
    {w w' : Omega} (hne : π w ≠ π w') (heq : π (T w) = π (T w')) :
    T w ≠ T w' ∧ π (T w) = π (T w') :=
  ⟨fun h => hne (by rw [hT h]), heq⟩

variable [Fintype R]

/-- **THEOREM** (one-way ⇒ registration ⇒ heat). For a whole whose step is onto and a step that is
one-way for the cut, at every step `k + 1` the record of the cut's description ticks, and there is
a realised branch on which every process that carries out the step exports heat: at least
`k_B T ln 2` per bit the count advances, and strictly more than zero. -/
theorem oneWay_registers [Nonempty Omega] (bath : Landauer.ThermalBath) (W : ForwardWhole Omega)
    (hs : Function.Surjective W.T) {π : Omega → R} (h : OneWay W.T π) (m₀ : R) (k : ℕ) :
    0 < (cutCount W (descRecord π) m₀).elapsed (k + 1) (k + 1 + 1) ∧
      (∃ o ∈ realizedObs W (descRecord π) (k + 1),
        ∀ proc : Landauer.ThermodynamicProcess (Ω := R) bath,
          Implements W (descRecord π) m₀ (k + 1) o proc → 0 < proc.heat) ∧
      ∃ o ∈ realizedObs W (descRecord π) (k + 1),
        ∀ proc : Landauer.ThermodynamicProcess (Ω := R) bath,
          Implements W (descRecord π) m₀ (k + 1) o proc →
            bath.kT * Real.log 2 * (cutCount W (descRecord π) m₀).elapsed (k + 1) (k + 1 + 1) ≤
              proc.heat := by
  classical
  have ht := (desc_tick_iff_oneWay W hs π m₀ k).2 h
  exact ⟨ht, (cut_tick_iff_heat bath W _ m₀ (k + 1)).1 ht, cut_step_heat_ge bath W _ m₀ (k + 1)⟩

/-- **THEOREM** (two-way ⇒ no record; one-way ⇒ record). For a whole whose step is onto, the
record of the cut's description has count zero at every step if and only if the cut can undo the
step from what it holds; otherwise it ticks at every step after the first. -/
theorem registers_iff_cannot_undo [Nonempty R] (W : ForwardWhole Omega)
    (hs : Function.Surjective W.T) (π : Omega → R) (m₀ : R) :
    ((∀ t, (cutCount W (descRecord π) m₀).count t = 0) ↔ Recoverable W.T π) ∧
      (¬ Recoverable W.T π → ∀ k,
        0 < (cutCount W (descRecord π) m₀).elapsed (k + 1) (k + 1 + 1)) := by
  rw [recoverable_iff_not_oneWay]
  refine ⟨desc_count_zero_iff W hs π m₀, fun h k => ?_⟩
  rw [not_not] at h
  exact (desc_tick_iff_oneWay W hs π m₀ k).2 h

/-- What the cut tells apart now and never again: two states it distinguishes whose descriptions
agree at every later step. The difference has gone beyond the cut and does not come back. -/
def LostForever (T : Omega → Omega) (π : Omega → R) : Prop :=
  ∃ w w', π w ≠ π w' ∧ ∀ n, 1 ≤ n → π (T^[n] w) = π (T^[n] w')

omit [Fintype R] in
/-- **THEOREM** (no horizon in a finite whole). In a whole with finitely many states and an
injective step, every step returns every state after a common period; so nothing the cut tells
apart is lost forever, for every cut. A horizon needs a whole with infinitely many states. -/
theorem finite_whole_returns [Finite Omega] {T : Omega → Omega} (hT : Function.Injective T) :
    (∃ p, 1 ≤ p ∧ ∀ w, T^[p] w = w) ∧ ∀ π : Omega → R, ¬ LostForever T π := by
  have hb : Function.Bijective T := Finite.injective_iff_bijective.1 hT
  let σ : Equiv.Perm Omega := Equiv.ofBijective T hb
  have hit : ∀ n w, T^[n] w = (σ ^ n) w := by
    intro n w
    rw [← Equiv.Perm.iterate_eq_pow]
    rfl
  have hp : ∃ p, 1 ≤ p ∧ ∀ w, T^[p] w = w := by
    refine ⟨orderOf σ, orderOf_pos σ, fun w => ?_⟩
    rw [hit, pow_orderOf_eq_one]; rfl
  refine ⟨hp, fun π ⟨w, w', hne, hall⟩ => ?_⟩
  obtain ⟨p, hp1, hpw⟩ := hp
  have := hall p hp1
  rw [hpw, hpw] at this
  exact hne this

end OneWay

/-! ## 2. The bits a cut merges when exchange crosses it -/

section Crossing

variable {ι S : Type*} [DecidableEq ι] [Fintype S] [DecidableEq S]

/-- The modes of the region `Q` whose content the exchange `σ` moves out of `Q`: the exchange
links that cross the region's boundary outward. -/
abbrev Crossing (σ : Equiv.Perm ι) (Q : Finset ι) : Type _ := {i : Q // σ i.1 ∉ Q}

/-- The number of exchange links that carry content out of `Q` at one step. -/
def crossCount (σ : Equiv.Perm ι) (Q : Finset ι) : ℕ := Fintype.card (Crossing σ Q)

/-- A description `m` of `Q` agrees with the description `o` one step later on every mode whose
content stays in `Q`. -/
def Agrees (σ : Equiv.Perm ι) (Q : Finset ι) (m o : Q → S) : Prop :=
  ∀ (i : Q) (h : σ i.1 ∈ Q), m i = o ⟨σ i.1, h⟩

omit [DecidableEq ι] [Fintype S] [DecidableEq S] in
theorem iterate_exchange_surjective (σ : Equiv.Perm ι) (k : ℕ) :
    Function.Surjective ((exchangeWhole (S := S) σ).toForwardWhole.T^[k]) :=
  (exchangeWhole_surjective σ).iterate k

omit [DecidableEq S] in
/-- **THEOREM** (the merged descriptions, exactly). The description record of `Q` under the
exchange, at step `k + 1` with observation `o`, holds as compatible states exactly the
descriptions that agree with `o` on every mode whose content stays in `Q`; the modes whose content
crossed out are free. -/
theorem mem_compat_exchange [Nonempty S] (σ : Equiv.Perm ι) (Q : Finset ι) (m₀ : Q → S) (k : ℕ)
    (o m : Q → S) :
    m ∈ compatibleMem (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀
      (k + 1) o ↔ Agrees σ Q m o := by
  rw [mem_compat_desc_succ]
  constructor
  · rintro ⟨w, rfl, hw⟩ i hi
    rw [Function.iterate_succ_apply'] at hw
    subst hw
    simp [restrict, exchangeWhole, ReversibleWhole.toForwardWhole, exchange_apply]
  · intro hag
    let v : ι → S := fun j => if hj : j ∈ Q then m ⟨j, hj⟩ else
      if hσ : σ j ∈ Q then o ⟨σ j, hσ⟩ else Classical.arbitrary S
    obtain ⟨w, hw⟩ := iterate_exchange_surjective (S := S) σ k v
    refine ⟨w, ?_, ?_⟩
    · rw [hw]; funext i; simp [v, restrict, i.2]
    · rw [Function.iterate_succ_apply', hw]
      funext q
      change v (σ.symm q.1) = o q
      by_cases hj : σ.symm q.1 ∈ Q
      · have h1 := hag ⟨σ.symm q.1, hj⟩ (by simp)
        simp only [v, hj, dite_true]
        rw [h1]; congr 1; ext; simp
      · have hq : σ (σ.symm q.1) ∈ Q := by simp
        simp only [v, hj, dite_false, hq, dite_true]
        congr 1; ext; simp

/-- The description built from the content `f` of the crossing modes and the agreed part `o`. -/
def extend (σ : Equiv.Perm ι) (Q : Finset ι) (o : Q → S) (f : Crossing σ Q → S) : Q → S :=
  fun i => if h : σ i.1 ∈ Q then o ⟨σ i.1, h⟩ else f ⟨i, h⟩

omit [Fintype S] [DecidableEq S] in
theorem extend_injective (σ : Equiv.Perm ι) (Q : Finset ι) (o : Q → S) :
    Function.Injective (extend σ Q o) := by
  intro f f' h
  funext c
  have := congrFun h c.1
  simpa [extend, c.2] using this

omit [Fintype S] [DecidableEq S] in
theorem agrees_iff_mem_range (σ : Equiv.Perm ι) (Q : Finset ι) (o m : Q → S) :
    Agrees σ Q m o ↔ m ∈ Set.range (extend σ Q o) := by
  constructor
  · intro hag
    refine ⟨fun c => m c.1, ?_⟩
    funext i
    by_cases h : σ i.1 ∈ Q
    · simp [extend, h, hag i h]
    · simp [extend, h]
  · rintro ⟨f, rfl⟩ i h
    simp [extend, h]

/-- **THEOREM** (the count of merged descriptions). At step `k + 1`, for every observation, the
description record of `Q` holds exactly `|S| ^ c` compatible states, `c` the number of exchange
links that carry content out of `Q`. -/
theorem card_compat_exchange [Nonempty S] (σ : Equiv.Perm ι) (Q : Finset ι) (m₀ : Q → S) (k : ℕ)
    (o : Q → S) :
    (compatibleMem (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀
      (k + 1) o).card = Fintype.card S ^ crossCount σ Q := by
  have hset : compatibleMem (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀
      (k + 1) o = (Finset.univ : Finset (Crossing σ Q → S)).image (extend σ Q o) := by
    ext m
    rw [mem_compat_exchange, agrees_iff_mem_range]
    simp
  rw [hset, Finset.card_image_of_injective _ (extend_injective σ Q o), Finset.card_univ,
    Fintype.card_fun, crossCount]

/-- **THEOREM** (bits registered per step = crossing links × bits per link). At every step after
the first, the record of the description of a finite region `Q` merges exactly
`c · log₂ |S|` bits, `c` the number of exchange links that carry content out of `Q`. -/
theorem stepMergedBits_exchange [Nonempty S] (σ : Equiv.Perm ι) (Q : Finset ι) (m₀ : Q → S)
    (k : ℕ) :
    stepMergedBits (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀ (k + 1) =
      crossCount σ Q * Real.logb 2 (Fintype.card S) := by
  set W := (exchangeWhole (S := S) σ).toForwardWhole
  have hat : ∀ o, stepMergedBitsAt W (descRecord (restrict Q)) m₀ (k + 1) o =
      crossCount σ Q * Real.logb 2 (Fintype.card S) := by
    intro o
    have hne : (compatibleMem W (descRecord (restrict Q)) m₀ (k + 1) o).Nonempty := by
      rw [← Finset.card_pos, card_compat_exchange]
      exact pow_pos Fintype.card_pos _
    have hpost : postUpdateMem W (descRecord (restrict Q)) m₀ (k + 1) o = {o} := by
      ext m
      rw [mem_postUpdateMem, Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨a, ha⟩ := hne; exact ⟨a, ha, rfl⟩
    unfold stepMergedBitsAt
    rw [hpost, card_compat_exchange, Finset.card_singleton]
    push_cast
    rw [Real.logb_pow, Real.logb_one, sub_zero]
  have hnn : 0 ≤ crossCount σ Q * Real.logb 2 (Fintype.card S) :=
    mul_nonneg (Nat.cast_nonneg _)
      (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos))
  refine le_antisymm (stepMergedBits_le_of_forall _ _ _ _ hnn fun o _ => (hat o).le) ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty (ι → S))
  rw [← hat (restrict Q (W.T^[k + 1] x))]
  exact stepMergedBitsAt_le_stepMergedBits _ _ _ _ ⟨x, rfl⟩

/-- **THEOREM** (the count of a region's description under exchange). The count up to step
`t + 1` is `t · c · log₂ |S|`. -/
theorem count_exchange [Nonempty S] (σ : Equiv.Perm ι) (Q : Finset ι) (m₀ : Q → S) (t : ℕ) :
    (cutCount (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀).count
      (t + 1) = t * (crossCount σ Q * Real.logb 2 (Fintype.card S)) := by
  induction t with
  | zero => simp [count_eq_sum, stepMergedBits_zero_eq_zero]
  | succ t ih =>
    rw [count_eq_sum, Finset.sum_range_succ, ← count_eq_sum, ih, stepMergedBits_exchange]
    push_cast; ring

/-- **THEOREM** (no crossing, no record; a crossing, a record). With at least two mode states, the
region's description record ticks at a step after the first exactly when some exchange link
carries content out of the region. -/
theorem tick_iff_crossing [Nonempty S] (hS : 2 ≤ Fintype.card S) (σ : Equiv.Perm ι)
    (Q : Finset ι) (m₀ : Q → S) (k : ℕ) :
    0 < (cutCount (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict Q)) m₀).elapsed
      (k + 1) (k + 1 + 1) ↔ ∃ i ∈ Q, σ i ∉ Q := by
  rw [elapsed_succ, stepMergedBits_exchange]
  have hlog : 0 < Real.logb 2 (Fintype.card S) :=
    Real.logb_pos one_lt_two (by exact_mod_cast hS)
  rw [mul_pos_iff_of_pos_right hlog, Nat.cast_pos, crossCount, Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨i, hi⟩⟩; exact ⟨i.1, i.2, hi⟩
  · rintro ⟨i, hi, hσ⟩; exact ⟨⟨⟨i, hi⟩, hσ⟩⟩

end Crossing

/-! ## 3. Why an area: the crossing links of a box in a lattice of exchange -/

section Lattice

theorem crossCount_eq {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (Q : Finset ι) :
    crossCount σ Q = (Q.filter fun x => σ x ∉ Q).card := by
  unfold crossCount
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun c => ⟨c.1.1, Finset.mem_filter.2 ⟨c.1.2, c.2⟩⟩
      invFun := fun x => ⟨⟨x.1, (Finset.mem_filter.1 x.2).1⟩, (Finset.mem_filter.1 x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The box `[0, N)^D` of sites of the lattice `ℤ^D`. -/
def box (D N : ℕ) : Finset (Fin D → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) N

/-- The sites of the box all of whose neighbours lie in the box: `[1, N − 1)^D`. -/
def interior (D N : ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (1 : ℤ) ((N : ℤ) - 1)

theorem card_box (D N : ℕ) : (box D N).card = N ^ D := by
  simp [box, Fintype.card_piFinset, Int.card_Ico]

theorem card_interior (D N : ℕ) : (interior D N).card = (N - 2) ^ D := by
  simp only [interior, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

theorem interior_subset (D N : ℕ) : interior D N ⊆ box D N := by
  intro x hx
  simp only [interior, box, Fintype.mem_piFinset, Finset.mem_Ico] at hx ⊢
  exact fun d => ⟨by linarith [(hx d).1], by linarith [(hx d).2]⟩

/-- The exchange is **local**: it moves the content of every site by at most one step in each
lattice direction. -/
def Local {D : ℕ} (σ : Equiv.Perm (Fin D → ℤ)) : Prop := ∀ x d, |σ x d - x d| ≤ 1

/-- **THEOREM**. A local exchange keeps the content of every interior site inside the box. -/
theorem local_interior_stays {D N : ℕ} {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ) {x : Fin D → ℤ}
    (hx : x ∈ interior D N) : σ x ∈ box D N := by
  simp only [interior, box, Fintype.mem_piFinset, Finset.mem_Ico] at hx ⊢
  intro d
  have h := abs_le.1 (hσ x d)
  exact ⟨by linarith [(hx d).1, h.1], by linarith [(hx d).2, h.2]⟩

/-- **THEOREM** (the boundary bound). For a local exchange, the links that carry content out of the
box `[0, N)^D` number at most `N^D − (N − 2)^D`: only the box's boundary layer can send content
out. -/
theorem crossCount_le_boundary {D N : ℕ} {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ) :
    crossCount σ (box D N) ≤ N ^ D - (N - 2) ^ D := by
  rw [crossCount_eq, ← card_box, ← card_interior,
    ← Finset.card_sdiff_of_subset (interior_subset D N)]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨hxQ, hout⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_sdiff.2 ⟨hxQ, fun hint => hout (local_interior_stays hσ hint)⟩

/-- The arithmetic of a boundary layer: `(b + c)^(d+1) ≤ b^(d+1) + (d+1)(b+c)^d c`. -/
theorem pow_succ_le_layer (b c d : ℕ) :
    (b + c) ^ (d + 1) ≤ b ^ (d + 1) + (d + 1) * (b + c) ^ d * c := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hb : b ^ (d + 1) ≤ (b + c) ^ (d + 1) := Nat.pow_le_pow_left (Nat.le_add_right b c) _
    calc (b + c) ^ (d + 1 + 1) = (b + c) * (b + c) ^ (d + 1) := by ring
      _ ≤ (b + c) * (b ^ (d + 1) + (d + 1) * (b + c) ^ d * c) := Nat.mul_le_mul_left _ ih
      _ = b ^ (d + 1 + 1) + c * b ^ (d + 1) + (d + 1) * (b + c) ^ (d + 1) * c := by ring
      _ ≤ b ^ (d + 1 + 1) + c * (b + c) ^ (d + 1) + (d + 1) * (b + c) ^ (d + 1) * c := by
          gcongr
      _ = b ^ (d + 1 + 1) + (d + 1 + 1) * (b + c) ^ (d + 1) * c := by ring

/-- **THEOREM** (an area). For a local exchange in `ℤ^(d+1)` and `N ≥ 2`, the links that carry
content out of the box `[0, N)^(d+1)` number at most `2 (d + 1) N^d`: the size of the box's
boundary, one dimension fewer than its `N^(d+1)` sites. -/
theorem crossCount_le_area {d N : ℕ} (hN : 2 ≤ N) {σ : Equiv.Perm (Fin (d + 1) → ℤ)}
    (hσ : Local σ) : crossCount σ (box (d + 1) N) ≤ 2 * (d + 1) * N ^ d := by
  have h := crossCount_le_boundary (N := N) hσ
  have hl := pow_succ_le_layer (N - 2) 2 d
  rw [show N - 2 + 2 = N by omega] at hl
  have : N ^ (d + 1) - (N - 2) ^ (d + 1) ≤ 2 * (d + 1) * N ^ d := by
    have := Nat.sub_le_of_le_add (by linarith [hl] : N ^ (d + 1) ≤ (d + 1) * N ^ d * 2 +
      (N - 2) ^ (d + 1))
    linarith
  exact h.trans this

/-- The unit step inward along the first lattice direction. -/
def e0 (d : ℕ) : Fin (d + 1) → ℤ := Pi.single 0 1

/-- **The conveyor**: the content of every site moves one step along `−e₀`. -/
def conveyor (d : ℕ) : Equiv.Perm (Fin (d + 1) → ℤ) := Equiv.addRight (-e0 d)

/-- **The jump**: the content of every site moves `N` steps along `−e₀`. Not local for `N ≥ 2`. -/
def jump (d N : ℕ) : Equiv.Perm (Fin (d + 1) → ℤ) := Equiv.addRight (-((N : ℤ) • e0 d))

theorem conveyor_local (d : ℕ) : Local (conveyor d) := by
  intro x j
  simp only [conveyor, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, e0, add_sub_cancel_left,
    abs_neg]
  by_cases h : j = 0
  · subst h; simp
  · simp [h]

/-- The face of the box at `x₀ = 0`: `N^d` sites. -/
theorem card_face (d N : ℕ) (hN : 1 ≤ N) :
    ((box (d + 1) N).filter fun x => x 0 = 0).card = N ^ d := by
  have hset : ((box (d + 1) N).filter fun x => x 0 = 0) =
      Fintype.piFinset (Fin.cons ({0} : Finset ℤ) fun _ => Finset.Ico (0 : ℤ) N) := by
    ext x
    simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico]
    constructor
    · rintro ⟨hx, h0⟩ j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [h0]
      · simp only [Fin.cons_succ, Finset.mem_Ico]; exact hx j.succ
    · intro hx
      have h0 : x 0 = 0 := by simpa using hx 0
      refine ⟨fun j => ?_, h0⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [h0]; exact ⟨le_rfl, by exact_mod_cast hN⟩
      · have := hx j.succ; simpa only [Fin.cons_succ, Finset.mem_Ico] using this
  rw [hset, Fintype.card_piFinset, Fin.prod_univ_succ]
  simp [Int.card_Ico]

/-- **THEOREM** (the area is attained). Under the conveyor the links that carry content out of the
box `[0, N)^(d+1)` are exactly those of its face `x₀ = 0`: `N^d` of them. -/
theorem crossCount_conveyor (d N : ℕ) (hN : 1 ≤ N) : crossCount (conveyor d) (box (d + 1) N) = N ^ d := by
  rw [crossCount_eq, ← card_face d N hN]
  congr 1
  ext x
  simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Ico, conveyor,
    Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, e0]
  constructor
  · rintro ⟨hx, hout⟩
    refine ⟨hx, ?_⟩
    by_contra h0
    apply hout
    intro j
    by_cases hj : j = 0
    · subst hj
      have := hx 0
      simp only [Pi.single_eq_same]
      constructor <;> omega
    · simp [hj, hx j]
  · rintro ⟨hx, h0⟩
    refine ⟨hx, fun h => ?_⟩
    have := (h 0).1
    simp only [Pi.single_eq_same, h0] at this
    omega

/-- **THEOREM** (a volume, without locality). Under the jump every site's content leaves the box:
the links that carry content out number `N^(d+1)`, the box's whole volume. -/
theorem crossCount_jump (d N : ℕ) : crossCount (jump d N) (box (d + 1) N) = N ^ (d + 1) := by
  rw [crossCount_eq, ← card_box]
  congr 1
  refine Finset.filter_true_of_mem fun x hx h => ?_
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hx h
  have h1 := (h 0).1
  have h2 := (hx 0).2
  simp only [jump, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, e0,
    Pi.single_eq_same, smul_eq_mul, mul_one] at h1
  omega

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- **THEOREM** (area, not volume: the count at the box). For a local exchange in `ℤ^(d+1)`, the
record of the description of the box `[0, N)^(d+1)` (`N ≥ 2`) merges at each step after the first
at most `2 (d + 1) N^d · log₂ |S|` bits; under the conveyor exactly `N^d · log₂ |S|`; under the
non-local jump `N^(d+1) · log₂ |S|`. At `d + 1 = 3`: at most `6 N²`, exactly `N²` for the
conveyor, `N³` for the jump (in units of `log₂ |S|`). -/
theorem area_not_volume {d N : ℕ} (hN : 2 ≤ N) (m₀ : box (d + 1) N → S) (k : ℕ) :
    (∀ σ : Equiv.Perm (Fin (d + 1) → ℤ), Local σ →
      stepMergedBits (exchangeWhole (S := S) σ).toForwardWhole (descRecord (restrict (box (d + 1) N)))
        m₀ (k + 1) ≤ (2 * (d + 1) * N ^ d : ℕ) * Real.logb 2 (Fintype.card S)) ∧
    stepMergedBits (exchangeWhole (S := S) (conveyor d)).toForwardWhole
        (descRecord (restrict (box (d + 1) N))) m₀ (k + 1) =
      (N ^ d : ℕ) * Real.logb 2 (Fintype.card S) ∧
    stepMergedBits (exchangeWhole (S := S) (jump d N)).toForwardWhole
        (descRecord (restrict (box (d + 1) N))) m₀ (k + 1) =
      (N ^ (d + 1) : ℕ) * Real.logb 2 (Fintype.card S) := by
  have hlog : 0 ≤ Real.logb 2 (Fintype.card S) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  refine ⟨fun σ hσ => ?_, ?_, ?_⟩
  · rw [stepMergedBits_exchange]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast crossCount_le_area hN hσ) hlog
  · rw [stepMergedBits_exchange, crossCount_conveyor d N (by omega)]
  · rw [stepMergedBits_exchange, crossCount_jump]

end Lattice

end

end Unification.RegistrationCore.HorizonCollapse

#print axioms Unification.RegistrationCore.HorizonCollapse.oneWay_kept_by_whole
#print axioms Unification.RegistrationCore.HorizonCollapse.oneWay_registers
#print axioms Unification.RegistrationCore.HorizonCollapse.registers_iff_cannot_undo
#print axioms Unification.RegistrationCore.HorizonCollapse.finite_whole_returns
#print axioms Unification.RegistrationCore.HorizonCollapse.mem_compat_exchange
#print axioms Unification.RegistrationCore.HorizonCollapse.card_compat_exchange
#print axioms Unification.RegistrationCore.HorizonCollapse.stepMergedBits_exchange
#print axioms Unification.RegistrationCore.HorizonCollapse.count_exchange
#print axioms Unification.RegistrationCore.HorizonCollapse.tick_iff_crossing
#print axioms Unification.RegistrationCore.HorizonCollapse.crossCount_le_boundary
#print axioms Unification.RegistrationCore.HorizonCollapse.crossCount_le_area
#print axioms Unification.RegistrationCore.HorizonCollapse.crossCount_conveyor
#print axioms Unification.RegistrationCore.HorizonCollapse.crossCount_jump
#print axioms Unification.RegistrationCore.HorizonCollapse.area_not_volume

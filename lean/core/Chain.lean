/-!
  The whole argument (Steps S1–S6) as a self-contained core Lean 4 model.

  Conventions:
  - Pure Lean 4 core stdlib only (no Mathlib, no lake).
  - No unproved placeholders, no user-declared axioms, no `native_decide`.
  - Every public theorem is audited at the bottom with `#print axioms`.

  Each section S1–S6 carries a plain-English docstring stating what the step
  claims, what the Lean theorems prove, and what they do NOT prove.
-/

namespace Chain

/-! ## Core finite-sum helpers over `Int` and `Rat` -/

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def finSumZ : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + finSumZ n (fun j => f j.succ)

/-- Finite sum of a `Rat`-valued function over `Fin n`. -/
def finSumQ : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + finSumQ n (fun j => f j.succ)

private theorem finSumQ_congr (n : Nat) (f g : Fin n → Rat) (h : ∀ j, f j = g j) :
    finSumQ n f = finSumQ n g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem finSumQ_eq_zero (n : Nat) (f : Fin n → Rat) (h : ∀ j, f j = 0) :
    finSumQ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumQ, ih _ (fun j => h j.succ), h 0, Rat.add_zero]

private theorem finSumQ_add (n : Nat) (f g : Fin n → Rat) :
    finSumQ n (fun j => f j + g j) = finSumQ n f + finSumQ n g := by
  induction n with
  | zero => simp only [finSumQ]; grind
  | succ n ih => rw [finSumQ, finSumQ, finSumQ, ih]; grind

private theorem finSumQ_mul_left (n : Nat) (c : Rat) (f : Fin n → Rat) :
    finSumQ n (fun j => c * f j) = c * finSumQ n f := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih => rw [finSumQ, finSumQ, ih]; grind

private theorem finSumQ_mul_right (n : Nat) (f : Fin n → Rat) (c : Rat) :
    finSumQ n (fun j => f j * c) = finSumQ n f * c := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih => rw [finSumQ, finSumQ, ih]; grind

private theorem finSumQ_swap (m n : Nat) (f : Fin m → Fin n → Rat) :
    finSumQ m (fun i => finSumQ n (fun j => f i j)) =
      finSumQ n (fun j => finSumQ m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumQ]
    exact (finSumQ_eq_zero n _ (fun _ => rfl)).symm
  | succ m ih =>
    simp only [finSumQ]
    rw [ih (fun i j => f i.succ j), ← finSumQ_add]

private theorem finSumQ_single {n : Nat} (k : Fin n) (f : Fin n → Rat)
    (h : ∀ j : Fin n, j ≠ k → f j = 0) :
    finSumQ n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      rw [finSumQ]
      have htail : finSumQ n (fun j => f j.succ) = 0 :=
        finSumQ_eq_zero n _ (fun j => h j.succ (Fin.succ_ne_zero j))
      rw [htail, Rat.add_zero]
    | succ k' =>
      rw [finSumQ]
      have h0 : f 0 = 0 := h 0 (Fin.succ_ne_zero k').symm
      rw [h0, Rat.zero_add]
      exact ih k' (fun j => f j.succ) (fun j hj => h j.succ (fun heq => hj (Fin.succ_inj.mp heq)))

private theorem finSumZ_cast_rat (n : Nat) (f : Fin n → Int) :
    (finSumZ n f : Rat) = finSumQ n (fun j => (f j : Rat)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumZ, finSumQ, ← ih]; simp

private def skipIdx {m : Nat} (p : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  if j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

private theorem finSumQ_skip_split : ∀ (m : Nat) (p : Fin (m + 1)) (f : Fin (m + 1) → Rat),
    finSumQ (m + 1) f = f p + finSumQ m (fun j => f (skipIdx p j)) := by
  intro m
  induction m with
  | zero =>
    intro p f
    have hp : p = 0 := Fin.ext (by omega)
    rw [hp]; simp [finSumQ]
  | succ m ihm =>
    intro p f
    cases p using Fin.cases with
    | zero => rw [finSumQ]; congr 1
    | succ p' =>
      rw [finSumQ, ihm p' (fun j => f j.succ), finSumQ]
      have h0 : skipIdx p'.succ (0 : Fin (m + 1)) = 0 := by
        apply Fin.ext; simp [skipIdx]
      have hsucc : ∀ j : Fin m, skipIdx p'.succ j.succ = (skipIdx p' j).succ := by
        intro j
        apply Fin.ext
        simp only [skipIdx, Fin.val_succ]
        split <;> split <;> simp_all
      rw [h0]
      have htail : finSumQ m (fun j => f (skipIdx p'.succ j.succ)) =
          finSumQ m (fun j => f (skipIdx p' j).succ) := by
        apply finSumQ_congr; intro j; rw [hsucc j]
      rw [htail]
      grind

private theorem homog_system_nontrivial :
    ∀ (k : Nat) (A : Fin k → Fin (k + 1) → Rat),
      ∃ v : Fin (k + 1) → Rat, (∃ j, v j ≠ 0) ∧ ∀ i : Fin k, finSumQ (k + 1) (fun j => A i j * v j) = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 1, ⟨0, by decide⟩, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro A
    by_cases hall0 : ∀ j : Fin (k + 2), A 0 j = 0
    · let A' : Fin k → Fin (k + 1) → Rat := fun i j => A i.succ (skipIdx (Fin.last (k + 1)) j)
      obtain ⟨v', ⟨j0, hj0⟩, hv'⟩ := ih A'
      let v : Fin (k + 2) → Rat := fun x =>
        if h : x.val < k + 1 then v' ⟨x.val, h⟩ else 0
      have hv_last : v (Fin.last (k + 1)) = 0 := by
        dsimp only [v, Fin.last]
        have hnot : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
        rw [dite_eq_right hnot]
      have hv_skip : ∀ j : Fin (k + 1), v (skipIdx (Fin.last (k + 1)) j) = v' j := by
        intro j
        have hsk : skipIdx (Fin.last (k + 1)) j = ⟨j.val, by omega⟩ := by simp [skipIdx]
        rw [hsk]
        dsimp only [v]
        rw [dite_eq_left j.isLt]
      refine ⟨v, ⟨skipIdx (Fin.last (k + 1)) j0, by rw [hv_skip]; exact hj0⟩, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => apply finSumQ_eq_zero; intro j; rw [hall0 j]; simp
      | succ i' =>
        rw [finSumQ_skip_split (k + 1) (Fin.last (k + 1))]
        rw [hv_last, Rat.mul_zero, Rat.zero_add]
        have heq : finSumQ (k + 1) (fun j => A i'.succ (skipIdx (Fin.last (k + 1)) j) *
            v (skipIdx (Fin.last (k + 1)) j)) =
            finSumQ (k + 1) (fun j => A' i' j * v' j) := by
          apply finSumQ_congr; intro j; rw [hv_skip]
        rw [heq, hv' i']
    · have hex : ∃ p : Fin (k + 2), A 0 p ≠ 0 := by
        apply Classical.byContradiction
        intro hne
        exact hall0 (fun j => Classical.byContradiction (fun h => hne ⟨j, h⟩))
      obtain ⟨p, hp⟩ := hex
      let A' : Fin k → Fin (k + 1) → Rat := fun i j =>
        A i.succ (skipIdx p j) - (A i.succ p / A 0 p) * A 0 (skipIdx p j)
      obtain ⟨w, ⟨j0, hj0⟩, hw⟩ := ih A'
      let vp : Rat := -(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) / A 0 p
      let v : Fin (k + 2) → Rat := fun x =>
        if hlt : x.val < p.val then w ⟨x.val, by omega⟩
        else if hgt : p.val < x.val then w ⟨x.val - 1, by omega⟩
        else vp
      have hv_skip : ∀ j : Fin (k + 1), v (skipIdx p j) = w j := by
        intro j
        by_cases hlt : j.val < p.val
        · have hsk : skipIdx p j = ⟨j.val, by omega⟩ := by simp [skipIdx, hlt]
          rw [hsk]; dsimp only [v]; rw [dite_eq_left hlt]
        · have hsk : skipIdx p j = ⟨j.val + 1, by omega⟩ := by simp [skipIdx, hlt]
          rw [hsk]; dsimp only [v]
          have h1 : ¬ (j.val + 1 < p.val) := by omega
          have h2 : p.val < j.val + 1 := by omega
          rw [dite_eq_right h1, dite_eq_left h2]
          congr 1
      have hv_p : v p = vp := by
        dsimp only [v]
        have h1 : ¬ (p.val < p.val) := Nat.lt_irrefl _
        rw [dite_eq_right h1, dite_eq_right h1]
      refine ⟨v, ⟨skipIdx p j0, by rw [hv_skip]; exact hj0⟩, ?_⟩
      intro i
      rw [finSumQ_skip_split (k + 1) p]
      have htail : finSumQ (k + 1) (fun j => A i (skipIdx p j) * v (skipIdx p j)) =
          finSumQ (k + 1) (fun j => A i (skipIdx p j) * w j) := by
        apply finSumQ_congr; intro j; rw [hv_skip]
      rw [hv_p, htail]
      cases i using Fin.cases with
      | zero =>
        dsimp only [vp]
        have hcancel : A 0 p * (-(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) / A 0 p) =
            -(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) := by grind
        rw [hcancel]; grind
      | succ i' =>
        have hwi := hw i'
        have hexpand : finSumQ (k + 1) (fun j => A' i' j * w j) =
            finSumQ (k + 1) (fun j => A i'.succ (skipIdx p j) * w j) +
            (-(A i'.succ p / A 0 p)) * finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j) := by
          rw [← finSumQ_mul_left, ← finSumQ_add]
          apply finSumQ_congr; intro j; dsimp only [A']; grind
        rw [hexpand] at hwi
        dsimp only [vp]
        have hrearr : A i'.succ p * (-(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) / A 0 p) =
            (-(A i'.succ p / A 0 p)) * finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j) := by grind
        rw [hrearr]; grind

/-! ============================================================================
  Step S1: Nonlocal correlations — same cut ranks, different wholes
  ============================================================================

  CLAIM (S1):
  The system has nonlocal correlations: content carried by relations among
  parts that no single cut carries.

  WHAT LEAN PROVES HERE (self-contained `n = 2` version of `WholeAndCuts.lean` §C):
  - `s1_same_cut_ranks_T2_D4`: the `2 × 2` matrix multiplication tensor `T_2`
    and the 4-component pointwise product tensor `D_4` have identical cut ranks:
    all three `4 × 16` flattenings of both tensors have full row rank 4 over `Rat`.
  - `s1_different_wholes_slices`: despite having identical cut ranks, the two
    wholes differ in their slices: `D_4` has a nonzero rank-1 slice (one part
    can be isolated alone), whereas NO nonzero mode-1 slice of `T_2` has rank
    at most 1 (every nonzero slice of `T_2` couples at least two pairs).

  WHAT LEAN DOES NOT PROVE HERE:
  - It does not prove that a physical fluid obeys `T_n` rather than `D_{n^2}`.
  - General-`n` slice-rank lower bounds live in `WholeAndCuts.lean`; here we
    keep the `n = 2` witness small and self-contained.
-/

/-- A three-leg tensor of side `d` over scalar type `R`. -/
abbrev Tensor3 (d : Nat) (R : Type) := Fin d → Fin d → Fin d → R

/-- The `n × n` matrix multiplication tensor `T_n` over `Int`. -/
def mulTensorZ (n : Nat) : Tensor3 (n * n) Int :=
  fun a b c =>
    if a.val % n = b.val / n ∧ b.val % n = c.val / n ∧ c.val % n = a.val / n then 1 else 0

/-- The `n × n` matrix multiplication tensor `T_n` over `Rat`. -/
def mulTensorQ (n : Nat) : Tensor3 (n * n) Rat :=
  fun a b c => (mulTensorZ n a b c : Rat)

/-- The `d`-channel diagonal (shared-label) tensor `D_d` over `Int`. -/
def diagTensorZ (d : Nat) : Tensor3 d Int :=
  fun a b c => if a = b ∧ b = c then 1 else 0

/-- The `d`-channel diagonal (shared-label) tensor `D_d` over `Rat`. -/
def diagTensorQ (d : Nat) : Tensor3 d Rat :=
  fun a b c => (diagTensorZ d a b c : Rat)

/-- Mode-1 flattening of a 3-tensor into a `d × d^2` matrix. -/
def flatten1 {d : Nat} {R : Type} (T : Tensor3 d R) : Fin d → Fin (d * d) → R :=
  fun a col =>
    if hd : 0 < d then
      T a ⟨col.val / d, Nat.div_lt_of_lt_mul col.isLt⟩ ⟨col.val % d, Nat.mod_lt col.val hd⟩
    else Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ a)

/-- Mode-2 flattening of a 3-tensor into a `d × d^2` matrix. -/
def flatten2 {d : Nat} {R : Type} (T : Tensor3 d R) : Fin d → Fin (d * d) → R :=
  fun b col =>
    if hd : 0 < d then
      T ⟨col.val % d, Nat.mod_lt col.val hd⟩ b ⟨col.val / d, Nat.div_lt_of_lt_mul col.isLt⟩
    else Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ b)

/-- Mode-3 flattening of a 3-tensor into a `d × d^2` matrix. -/
def flatten3 {d : Nat} {R : Type} (T : Tensor3 d R) : Fin d → Fin (d * d) → R :=
  fun c col =>
    if hd : 0 < d then
      T ⟨col.val / d, Nat.div_lt_of_lt_mul col.isLt⟩ ⟨col.val % d, Nat.mod_lt col.val hd⟩ c
    else Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ c)

/-- Rectangular matrix product over `Int`. -/
def rectMulZ {r k c : Nat} (M : Fin r → Fin k → Int) (N : Fin k → Fin c → Int) :
    Fin r → Fin c → Int :=
  fun i j => finSumZ k (fun t => M i t * N t j)

/-- Rectangular matrix product over `Rat`. -/
def rectMulQ {r k c : Nat} (M : Fin r → Fin k → Rat) (N : Fin k → Fin c → Rat) :
    Fin r → Fin c → Rat :=
  fun i j => finSumQ k (fun t => M i t * N t j)

private def T2RightInv : Fin 16 → Fin 4 → Int :=
  fun col row =>
    let b := col.val / 4
    let c := col.val % 4
    if b = (row.val % 2) * 2 ∧ c = row.val / 2 then 1 else 0

private def D4RightInv : Fin 16 → Fin 4 → Int :=
  fun col row => if col.val = row.val * 4 + row.val then 1 else 0

private theorem T2_right_inv_dec :
    (∀ i j : Fin 4, rectMulZ (flatten1 (mulTensorZ 2)) T2RightInv i j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, rectMulZ (flatten2 (mulTensorZ 2)) T2RightInv i j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, rectMulZ (flatten3 (mulTensorZ 2)) T2RightInv i j = if i = j then 1 else 0) := by
  decide

private theorem D4_right_inv_dec :
    (∀ i j : Fin 4, rectMulZ (flatten1 (diagTensorZ 4)) D4RightInv i j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, rectMulZ (flatten2 (diagTensorZ 4)) D4RightInv i j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, rectMulZ (flatten3 (diagTensorZ 4)) D4RightInv i j = if i = j then 1 else 0) := by
  decide

private theorem rectMulZ_lift_rat {r k : Nat} (M : Fin r → Fin k → Int) (N : Fin k → Fin r → Int)
    (h : ∀ i j : Fin r, rectMulZ M N i j = if i = j then 1 else 0) :
    ∀ i j : Fin r, rectMulQ (fun a b => (M a b : Rat)) (fun a b => (N a b : Rat)) i j =
      if i = j then 1 else 0 := by
  intro i j
  have hi := congrArg (fun z : Int => (z : Rat)) (h i j)
  unfold rectMulZ at hi
  rw [finSumZ_cast_rat] at hi
  unfold rectMulQ
  have hcast : finSumQ k (fun t => ((M i t * N t j : Int) : Rat)) =
      finSumQ k (fun t => (M i t : Rat) * (N t j : Rat)) := by
    apply finSumQ_congr; intro t; simp
  rw [← hcast, hi]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]; rfl
  · rw [ite_eq_right hij, ite_eq_right hij]; rfl

private theorem right_inv_rows_independent {r c : Nat} (M : Fin r → Fin c → Rat)
    (R : Fin c → Fin r → Rat)
    (hMR : ∀ i j : Fin r, rectMulQ M R i j = if i = j then 1 else 0) :
    ∀ v : Fin r → Rat, (∀ k : Fin c, finSumQ r (fun i => v i * M i k) = 0) → ∀ j : Fin r, v j = 0 := by
  intro v hv j
  have hzero : finSumQ c (fun k => finSumQ r (fun i => v i * M i k) * R k j) = 0 := by
    apply finSumQ_eq_zero; intro k; rw [hv k]; simp
  have hswap : finSumQ c (fun k => finSumQ r (fun i => v i * M i k) * R k j) =
      finSumQ r (fun i => v i * rectMulQ M R i j) := by
    calc
      finSumQ c (fun k => finSumQ r (fun i => v i * M i k) * R k j)
          = finSumQ c (fun k => finSumQ r (fun i => v i * M i k * R k j)) := by
            apply finSumQ_congr; intro k; rw [← finSumQ_mul_right]
      _ = finSumQ r (fun i => finSumQ c (fun k => v i * M i k * R k j)) := finSumQ_swap c r _
      _ = finSumQ r (fun i => v i * finSumQ c (fun k => M i k * R k j)) := by
            apply finSumQ_congr; intro i
            rw [← finSumQ_mul_left]
            apply finSumQ_congr; intro k; grind
  rw [hswap] at hzero
  have hsingle : finSumQ r (fun i => v i * rectMulQ M R i j) = v j := by
    rw [finSumQ_single j]
    · rw [hMR j j]; simp
    · intro i hij; rw [hMR i j, ite_eq_right hij]; simp
  rw [hsingle] at hzero
  exact hzero

/-- S1 (same cut ranks): all three flattenings of `T_2` and `D_4` have linearly independent rows
    over `Rat`, so every one-leg cut of both tensors has exact rank 4. -/
theorem s1_same_cut_ranks_T2_D4 :
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten1 (mulTensorQ 2) i k) = 0) → ∀ j, v j = 0) ∧
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten2 (mulTensorQ 2) i k) = 0) → ∀ j, v j = 0) ∧
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten3 (mulTensorQ 2) i k) = 0) → ∀ j, v j = 0) ∧
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten1 (diagTensorQ 4) i k) = 0) → ∀ j, v j = 0) ∧
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten2 (diagTensorQ 4) i k) = 0) → ∀ j, v j = 0) ∧
    (∀ v : Fin 4 → Rat, (∀ k, finSumQ 4 (fun i => v i * flatten3 (diagTensorQ 4) i k) = 0) → ∀ j, v j = 0) := by
  have hT := T2_right_inv_dec
  have hD := D4_right_inv_dec
  have hf1T : flatten1 (mulTensorQ 2) = fun a b => ((flatten1 (mulTensorZ 2) a b : Int) : Rat) := by
    funext a b; simp [flatten1, mulTensorQ]
  have hf2T : flatten2 (mulTensorQ 2) = fun a b => ((flatten2 (mulTensorZ 2) a b : Int) : Rat) := by
    funext a b; simp [flatten2, mulTensorQ]
  have hf3T : flatten3 (mulTensorQ 2) = fun a b => ((flatten3 (mulTensorZ 2) a b : Int) : Rat) := by
    funext a b; simp [flatten3, mulTensorQ]
  have hf1D : flatten1 (diagTensorQ 4) = fun a b => ((flatten1 (diagTensorZ 4) a b : Int) : Rat) := by
    funext a b; simp [flatten1, diagTensorQ]
  have hf2D : flatten2 (diagTensorQ 4) = fun a b => ((flatten2 (diagTensorZ 4) a b : Int) : Rat) := by
    funext a b; simp [flatten2, diagTensorQ]
  have hf3D : flatten3 (diagTensorQ 4) = fun a b => ((flatten3 (diagTensorZ 4) a b : Int) : Rat) := by
    funext a b; simp [flatten3, diagTensorQ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf1T]; exact right_inv_rows_independent _ (fun a b => (T2RightInv a b : Rat))
      (rectMulZ_lift_rat (flatten1 (mulTensorZ 2)) T2RightInv hT.1)
  · rw [hf2T]; exact right_inv_rows_independent _ (fun a b => (T2RightInv a b : Rat))
      (rectMulZ_lift_rat (flatten2 (mulTensorZ 2)) T2RightInv hT.2.1)
  · rw [hf3T]; exact right_inv_rows_independent _ (fun a b => (T2RightInv a b : Rat))
      (rectMulZ_lift_rat (flatten3 (mulTensorZ 2)) T2RightInv hT.2.2)
  · rw [hf1D]; exact right_inv_rows_independent _ (fun a b => (D4RightInv a b : Rat))
      (rectMulZ_lift_rat (flatten1 (diagTensorZ 4)) D4RightInv hD.1)
  · rw [hf2D]; exact right_inv_rows_independent _ (fun a b => (D4RightInv a b : Rat))
      (rectMulZ_lift_rat (flatten2 (diagTensorZ 4)) D4RightInv hD.2.1)
  · rw [hf3D]; exact right_inv_rows_independent _ (fun a b => (D4RightInv a b : Rat))
      (rectMulZ_lift_rat (flatten3 (diagTensorZ 4)) D4RightInv hD.2.2)

/-- Mode-1 slice of a 3-tensor contracted along dual vector `α`. -/
def slice1 {d : Nat} (T : Tensor3 d Rat) (α : Fin d → Rat) : Fin d → Fin d → Rat :=
  fun b c => finSumQ d (fun a => α a * T a b c)

/-- A rational matrix has rank at most 1 if it factors as an outer product `u i * v j`. -/
def IsRankLeOne {r c : Nat} (M : Fin r → Fin c → Rat) : Prop :=
  ∃ (u : Fin r → Rat) (v : Fin c → Rat), ∀ i j, M i j = u i * v j

private theorem rank_le_one_minor_zero {r c : Nat} (M : Fin r → Fin c → Rat) (h : IsRankLeOne M)
    (i1 i2 : Fin r) (j1 j2 : Fin c) :
    M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1 = 0 := by
  rcases h with ⟨u, v, huv⟩
  rw [huv i1 j1, huv i2 j2, huv i1 j2, huv i2 j1]
  grind

private theorem T2_slice1_entry (α : Fin 4 → Rat) (j k k' i : Fin 2) :
    let b : Fin 4 := ⟨j.val * 2 + k.val, by omega⟩
    let c : Fin 4 := ⟨k'.val * 2 + i.val, by omega⟩
    let a0 : Fin 4 := ⟨i.val * 2 + j.val, by omega⟩
    slice1 (mulTensorQ 2) α b c = if k = k' then α a0 else 0 := by
  intro b c a0
  have hb_div : b.val / 2 = j.val := by change (j.val * 2 + k.val) / 2 = j.val; omega
  have hb_mod : b.val % 2 = k.val := by change (j.val * 2 + k.val) % 2 = k.val; omega
  have hc_div : c.val / 2 = k'.val := by change (k'.val * 2 + i.val) / 2 = k'.val; omega
  have hc_mod : c.val % 2 = i.val := by change (k'.val * 2 + i.val) % 2 = i.val; omega
  have ha0_div : a0.val / 2 = i.val := by change (i.val * 2 + j.val) / 2 = i.val; omega
  have ha0_mod : a0.val % 2 = j.val := by change (i.val * 2 + j.val) % 2 = j.val; omega
  unfold slice1
  by_cases hkk : k = k'
  · rw [ite_eq_left hkk, finSumQ_single a0]
    · unfold mulTensorQ mulTensorZ
      rw [ha0_mod, hb_div, hb_mod, hc_div, hc_mod, ha0_div, hkk]; simp
    · intro a ha
      unfold mulTensorQ mulTensorZ
      have hcond : ¬ (a.val % 2 = b.val / 2 ∧ b.val % 2 = c.val / 2 ∧ c.val % 2 = a.val / 2) := by
        rintro ⟨h1, _, h3⟩
        apply ha; apply Fin.ext
        change a.val = i.val * 2 + j.val
        omega
      rw [ite_eq_right hcond]; simp
  · rw [ite_eq_right hkk]
    apply finSumQ_eq_zero; intro a
    unfold mulTensorQ mulTensorZ
    have hcond : ¬ (a.val % 2 = b.val / 2 ∧ b.val % 2 = c.val / 2 ∧ c.val % 2 = a.val / 2) := by
      rintro ⟨_, h2, _⟩
      exact hkk (Fin.ext (by omega))
    rw [ite_eq_right hcond]; simp

/-- S1 (different wholes): `D_4` has a nonzero rank-1 slice, whereas no nonzero mode-1 slice of `T_2`
    has rank at most 1. -/
theorem s1_different_wholes_slices :
    (∃ α : Fin 4 → Rat, (∃ b c, slice1 (diagTensorQ 4) α b c ≠ 0) ∧ IsRankLeOne (slice1 (diagTensorQ 4) α)) ∧
    (∀ α : Fin 4 → Rat, (∃ a, α a ≠ 0) → ¬ IsRankLeOne (slice1 (mulTensorQ 2) α)) := by
  constructor
  · let e0 : Fin 4 → Rat := fun i => if i = 0 then 1 else 0
    have h1 : ∀ b c : Fin 4, slice1 (diagTensorQ 4) e0 b c = e0 b * e0 c := by
      intro b c; unfold slice1
      rw [finSumQ_single (0 : Fin 4)]
      · unfold diagTensorQ diagTensorZ e0
        by_cases hb : b = 0
        · by_cases hc : c = 0
          · rw [hb, hc]; simp
          · rw [hb, ite_eq_left rfl, ite_eq_right hc]; simp [Ne.symm hc]
        · rw [ite_eq_right hb]; simp [Ne.symm hb]
      · intro a ha; simp [e0, ha]
    exact ⟨e0, ⟨0, 0, by rw [h1]; simp [e0]⟩, ⟨e0, e0, h1⟩⟩
  · intro α ⟨a0, ha0⟩ hr1
    let i0 : Fin 2 := ⟨a0.val / 2, by omega⟩
    let j0 : Fin 2 := ⟨a0.val % 2, by omega⟩
    have ha0_eq : (⟨i0.val * 2 + j0.val, by omega⟩ : Fin 4) = a0 := by
      apply Fin.ext; change (a0.val / 2) * 2 + a0.val % 2 = a0.val; omega
    let r0 : Fin 4 := ⟨j0.val * 2 + 0, by omega⟩
    let r1 : Fin 4 := ⟨j0.val * 2 + 1, by omega⟩
    let c0 : Fin 4 := ⟨0 * 2 + i0.val, by omega⟩
    let c1 : Fin 4 := ⟨1 * 2 + i0.val, by omega⟩
    have h00 : slice1 (mulTensorQ 2) α r0 c0 = α a0 := by
      have h := T2_slice1_entry α j0 0 0 i0; dsimp only at h
      rw [ite_eq_left rfl, ha0_eq] at h; exact h
    have h11 : slice1 (mulTensorQ 2) α r1 c1 = α a0 := by
      have h := T2_slice1_entry α j0 1 1 i0; dsimp only at h
      rw [ite_eq_left rfl, ha0_eq] at h; exact h
    have h01 : slice1 (mulTensorQ 2) α r0 c1 = 0 := by
      have h := T2_slice1_entry α j0 0 1 i0; dsimp only at h
      rw [ite_eq_right (by decide)] at h; exact h
    have h10 : slice1 (mulTensorQ 2) α r1 c0 = 0 := by
      have h := T2_slice1_entry α j0 1 0 i0; dsimp only at h
      rw [ite_eq_right (by decide)] at h; exact h
    have hmin := rank_le_one_minor_zero (slice1 (mulTensorQ 2) α) hr1 r0 r1 c0 c1
    rw [h00, h11, h01, h10] at hmin
    have hsq : α a0 * α a0 = 0 := by grind
    rcases Rat.mul_eq_zero.mp hsq with h | h <;> exact ha0 h

/-! ============================================================================
  Step S2: Nothing built from the parts alone reproduces the whole
  ============================================================================

  CLAIM (S2):
  Because the whole carries relational content absent from any single cut,
  nothing built from a shared label of cut size (`D_4`) can reproduce `T_2`.

  WHAT LEAN PROVES HERE:
  - `s2_D4_rank_le_four`: `D_4` has tensor rank at most 4.
  - `s2_T2_not_rank_le_four`: `T_2` has NO rank-4 decomposition over `Rat`.
  - `s2_T2_not_restriction_of_D4`: `T_2` is NOT a linear restriction of `D_4`.

  WHAT LEAN DOES NOT PROVE HERE:
  - It proves `rank(T_2) > 4` (the `n = 2` case), not the asymptotic exponent
    `rank(T_n) = n^(9/4 + o(1))` (which is OpenAI's result, taken as an input in S3/S6).
-/

/-- A 3-tensor has tensor rank at most `r` over `Rat`. -/
def TensorRankLe {d : Nat} (T : Tensor3 d Rat) (r : Nat) : Prop :=
  ∃ (A B C : Fin d → Fin r → Rat),
    ∀ x y z : Fin d, T x y z = finSumQ r (fun t => A x t * B y t * C z t)

/-- Linear restriction `T ≤ U` over `Rat`. -/
def TensorRestricts {d1 d2 : Nat} (T : Tensor3 d1 Rat) (U : Tensor3 d2 Rat) : Prop :=
  ∃ (A B C : Fin d1 → Fin d2 → Rat),
    ∀ x y z : Fin d1,
      T x y z = finSumQ d2 (fun a => finSumQ d2 (fun b => finSumQ d2 (fun c =>
        A x a * B y b * C z c * U a b c)))

/-- S2 (baseline): `D_4` has tensor rank at most 4. -/
theorem s2_D4_rank_le_four : TensorRankLe (diagTensorQ 4) 4 := by
  let I : Fin 4 → Fin 4 → Rat := fun x t => if x = t then 1 else 0
  refine ⟨I, I, I, ?_⟩
  intro x y z
  rw [finSumQ_single x]
  · unfold diagTensorQ diagTensorZ I
    by_cases hxy : x = y
    · by_cases hyz : y = z
      · rw [hxy, hyz]; simp
      · rw [hxy]; simp [hyz, Ne.symm hyz]
    · simp [hxy, Ne.symm hxy]
  · intro t ht; simp [I, Ne.symm ht]

/-- S2 (rank separation): `T_2` has no rank-4 decomposition over `Rat`. -/
theorem s2_T2_not_rank_le_four : ¬ TensorRankLe (mulTensorQ 2) 4 := by
  rintro ⟨A, B, C, hT⟩
  let M : Fin 3 → Fin 4 → Rat := fun r x => A x r.succ
  obtain ⟨α, hα_nz, hα_orth⟩ := homog_system_nontrivial 3 M
  apply s1_different_wholes_slices.2 α hα_nz
  let s0 : Rat := finSumQ 4 (fun x => α x * A x 0)
  refine ⟨fun y => s0 * B y 0, fun z => C z 0, ?_⟩
  intro y z
  unfold slice1
  calc
    finSumQ 4 (fun x => α x * mulTensorQ 2 x y z)
        = finSumQ 4 (fun x => α x * finSumQ 4 (fun t => A x t * B y t * C z t)) := by
          apply finSumQ_congr; intro x; rw [hT x y z]
    _ = finSumQ 4 (fun x => finSumQ 4 (fun t => (α x * A x t) * (B y t * C z t))) := by
          apply finSumQ_congr; intro x
          rw [← finSumQ_mul_left]
          apply finSumQ_congr; intro t; grind
    _ = finSumQ 4 (fun t => finSumQ 4 (fun x => (α x * A x t) * (B y t * C z t))) :=
          finSumQ_swap 4 4 _
    _ = finSumQ 4 (fun t => finSumQ 4 (fun x => α x * A x t) * (B y t * C z t)) := by
          apply finSumQ_congr; intro t; rw [finSumQ_mul_right]
    _ = s0 * (B y 0 * C z 0) := by
          rw [finSumQ_single (0 : Fin 4)]
          · intro t ht
            cases t using Fin.cases with
            | zero => exact absurd rfl ht
            | succ r =>
              have hr := hα_orth r
              have hcomm : finSumQ 4 (fun x => α x * A x r.succ) =
                  finSumQ 4 (fun x => M r x * α x) := by
                apply finSumQ_congr; intro x; dsimp only [M]; grind
              rw [hcomm, hr]; simp
    _ = (s0 * B y 0) * C z 0 := by grind

/-- S2 (no restriction from parts): `T_2` is not a linear restriction of `D_4`. -/
theorem s2_T2_not_restriction_of_D4 : ¬ TensorRestricts (mulTensorQ 2) (diagTensorQ 4) := by
  rintro ⟨A, B, C, hT⟩
  apply s2_T2_not_rank_le_four
  refine ⟨A, B, C, ?_⟩
  intro x y z
  rw [hT x y z]
  apply finSumQ_congr; intro a
  rw [finSumQ_single a]
  · rw [finSumQ_single a]
    · unfold diagTensorQ diagTensorZ; simp
    · intro c hca; unfold diagTensorQ diagTensorZ; rw [ite_eq_right (fun h => hca h.2.symm)]; simp
  · intro b hba
    apply finSumQ_eq_zero; intro c
    unfold diagTensorQ diagTensorZ
    rw [ite_eq_right (fun h => hba h.1.symm)]; simp

/-! ============================================================================
  Step S3: Registration — separated products, Strassen 7 vs naive 8, exponents
  ============================================================================

  CLAIM (S3):
  Reproducing a relational whole as separate recorded events ("registration")
  needs more separated products than any single cut sees, though fewer than
  the naive count. For side `n`, cuts see `n^2`, naive multiplication takes
  `n^3`, and OpenAI's result gives `omega = 9/4` (excess `1/4`).

  WHAT LEAN PROVES HERE:
  - A concrete model `ProductRecord n` of a list of `r` separated products for a
    bilinear law on `n × n` integer matrices, and the `Reproduces` predicate.
  - `s3_naive_reproduces`: the standard 8-product record reproduces `2 × 2`
    integer matrix multiplication for ALL `A, B : IntMat 2`.
  - `s3_strassen_reproduces`: Strassen's 7-product record reproduces `2 × 2`
    integer matrix multiplication for ALL `A, B : IntMat 2` (all four entries).
  - `s3_exponent_order`: exact rational inequalities `2 < 9/4 < 3` and
    `9/4 - 2 = 1/4`.
  - `s3_side_powers`, `s3_recursion_counts_le`, `s3_recursion_counts_strict`:
    for side `2^k`, cut size `(2^k)^2 = 4^k`, Strassen recursion `7^k`, and
    naive `(2^k)^3 = 8^k` satisfy `4^k ≤ 7^k ≤ 8^k` for all `k` and strict
    `4^k < 7^k < 8^k` for all `k ≥ 1`.

  WHAT LEAN DOES NOT PROVE HERE:
  - It does not prove OpenAI's asymptotic theorem `omega = 9/4` (taken as an
    established external input).
  - It proves `rank(T_2) ≤ 7` and (from S2) `rank(T_2) > 4`; it does not prove
    Winograd's exact lower bound `rank(T_2) ≥ 7`.
-/

/-- Square `n × n` integer matrices. -/
abbrev IntMat (n : Nat) := Fin n → Fin n → Int

/-- Standard `n × n` integer matrix multiplication. -/
def matMulZ {n : Nat} (A B : IntMat n) : IntMat n :=
  fun i k => finSumZ n (fun j => A i j * B j k)

/-- Entrywise Frobenius inner product `∑_{i,j} U_{ij} A_{ij}` over `Int`. -/
def matDotZ {n : Nat} (U A : IntMat n) : Int :=
  finSumZ n (fun i => finSumZ n (fun j => U i j * A i j))

/-- One separated scalar product `(u, v, w)`: evaluates `⟨u, A⟩ · ⟨v, B⟩ · w`. -/
structure ProductTerm (n : Nat) where
  u : IntMat n
  v : IntMat n
  w : IntMat n

/-- A record of `r` separated products is a list of `r` product terms. -/
abbrev ProductRecord (n : Nat) := List (ProductTerm n)

/-- Evaluate a record of separated products on `(A, B)`. -/
def evalRecord {n : Nat} (rec : ProductRecord n) (A B : IntMat n) : IntMat n :=
  fun i k => rec.foldr (fun t acc => matDotZ t.u A * matDotZ t.v B * t.w i k + acc) 0

/-- A record reproduces a bilinear matrix law if its evaluation matches every entry for all inputs. -/
def Reproduces {n : Nat} (rec : ProductRecord n) (law : IntMat n → IntMat n → IntMat n) : Prop :=
  ∀ (A B : IntMat n) (i k : Fin n), evalRecord rec A B i k = law A B i k

/-- Constructor for an explicit `2 × 2` integer matrix. -/
def mat2 (a00 a01 a10 a11 : Int) : IntMat 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => a00
  | 0, 1 => a01
  | 1, 0 => a10
  | _, _ => a11

/-- The naive 8-product record for `2 × 2` matrix multiplication. -/
def naiveRecord2 : ProductRecord 2 :=
  [ ⟨mat2 1 0 0 0, mat2 1 0 0 0, mat2 1 0 0 0⟩,
    ⟨mat2 0 1 0 0, mat2 0 0 1 0, mat2 1 0 0 0⟩,
    ⟨mat2 1 0 0 0, mat2 0 1 0 0, mat2 0 1 0 0⟩,
    ⟨mat2 0 1 0 0, mat2 0 0 0 1, mat2 0 1 0 0⟩,
    ⟨mat2 0 0 1 0, mat2 1 0 0 0, mat2 0 0 1 0⟩,
    ⟨mat2 0 0 0 1, mat2 0 0 1 0, mat2 0 0 1 0⟩,
    ⟨mat2 0 0 1 0, mat2 0 1 0 0, mat2 0 0 0 1⟩,
    ⟨mat2 0 0 0 1, mat2 0 0 0 1, mat2 0 0 0 1⟩ ]

/-- Strassen's 7-product record for `2 × 2` matrix multiplication. -/
def strassenRecord2 : ProductRecord 2 :=
  [ -- M1 = (a00 + a11)(b00 + b11) -> +c00, +c11
    ⟨mat2 1 0 0 1, mat2 1 0 0 1, mat2 1 0 0 1⟩,
    -- M2 = (a10 + a11)(b00) -> +c10, -c11
    ⟨mat2 0 0 1 1, mat2 1 0 0 0, mat2 0 0 1 (-1)⟩,
    -- M3 = (a00)(b01 - b11) -> +c01, +c11
    ⟨mat2 1 0 0 0, mat2 0 1 0 (-1), mat2 0 1 0 1⟩,
    -- M4 = (a11)(b10 - b00) -> +c00, +c10
    ⟨mat2 0 0 0 1, mat2 (-1) 0 1 0, mat2 1 0 1 0⟩,
    -- M5 = (a00 + a01)(b11) -> -c00, +c01
    ⟨mat2 1 1 0 0, mat2 0 0 0 1, mat2 (-1) 1 0 0⟩,
    -- M6 = (a10 - a00)(b00 + b01) -> +c11
    ⟨mat2 (-1) 0 1 0, mat2 1 1 0 0, mat2 0 0 0 1⟩,
    -- M7 = (a01 - a11)(b10 + b11) -> +c00
    ⟨mat2 0 1 0 (-1), mat2 0 0 1 1, mat2 1 0 0 0⟩ ]

private theorem matDotZ_two (U A : IntMat 2) :
    matDotZ U A =
      U 0 0 * A 0 0 + U 0 1 * A 0 1 + U 1 0 * A 1 0 + U 1 1 * A 1 1 := by
  unfold matDotZ
  simp only [finSumZ]
  change (U 0 0 * A 0 0 + (U 0 1 * A 0 1 + 0)) + ((U 1 0 * A 1 0 + (U 1 1 * A 1 1 + 0)) + 0) = _
  omega

private theorem matMulZ_two (A B : IntMat 2) (i k : Fin 2) :
    matMulZ A B i k = A i 0 * B 0 k + A i 1 * B 1 k := by
  unfold matMulZ
  simp only [finSumZ]
  change A i 0 * B 0 k + (A i 1 * B 1 k + 0) = _
  omega

/-- S3 (naive record length): the naive `2 × 2` record uses 8 separated products. -/
theorem s3_naive_length : naiveRecord2.length = 8 := rfl

/-- S3 (naive record exactness): the naive 8-product record reproduces `2 × 2` integer matrix multiplication. -/
theorem s3_naive_reproduces : Reproduces naiveRecord2 (@matMulZ 2) := by
  intro A B i k
  rcases i with ⟨iv, hiv⟩
  rcases k with ⟨kv, hkv⟩
  have hcases : (iv = 0 ∨ iv = 1) ∧ (kv = 0 ∨ kv = 1) := by omega
  rcases hcases with ⟨rfl | rfl, rfl | rfl⟩ <;>
  · unfold evalRecord naiveRecord2
    simp only [List.foldr_cons, List.foldr_nil, matDotZ_two, matMulZ_two, mat2]
    grind

/-- S3 (Strassen record length): Strassen's `2 × 2` record uses 7 separated products. -/
theorem s3_strassen_length : strassenRecord2.length = 7 := rfl

/-- S3 (Strassen exactness): Strassen's 7-product record reproduces all four entries of `2 × 2`
    integer matrix multiplication for arbitrary integer matrices `A` and `B`. -/
theorem s3_strassen_reproduces : Reproduces strassenRecord2 (@matMulZ 2) := by
  intro A B i k
  rcases i with ⟨iv, hiv⟩
  rcases k with ⟨kv, hkv⟩
  have hcases : (iv = 0 ∨ iv = 1) ∧ (kv = 0 ∨ kv = 1) := by omega
  rcases hcases with ⟨rfl | rfl, rfl | rfl⟩ <;>
  · unfold evalRecord strassenRecord2
    simp only [List.foldr_cons, List.foldr_nil, matDotZ_two, matMulZ_two, mat2]
    grind

/-- S3 (exponent arithmetic): cuts exponent `2 < 9/4 < 3` naive exponent, with excess `9/4 - 2 = 1/4`. -/
theorem s3_exponent_order :
    (2 : Rat) < (9 / 4 : Rat) ∧ (9 / 4 : Rat) < (3 : Rat) ∧ (9 / 4 : Rat) - 2 = 1 / 4 := by
  grind

/-- S3 (side powers): for side `2^k`, cut size `(2^k)^2 = 4^k` and naive count `(2^k)^3 = 8^k`. -/
theorem s3_side_powers (k : Nat) : (2 ^ k) ^ 2 = 4 ^ k ∧ (2 ^ k) ^ 3 = 8 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h2, h3⟩
    constructor
    · calc
        (2 ^ (k + 1)) ^ 2 = (2 ^ k * 2) * (2 ^ k * 2) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        _ = (2 ^ k) ^ 2 * 4 := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
        _ = 4 ^ k * 4 := by rw [h2]
        _ = 4 ^ (k + 1) := by rw [Nat.pow_succ]
    · calc
        (2 ^ (k + 1)) ^ 3 = (2 ^ k * 2) * ((2 ^ k * 2) * (2 ^ k * 2)) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          grind
        _ = (2 ^ k) ^ 3 * 8 := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          grind
        _ = 8 ^ k * 8 := by rw [h3]
        _ = 8 ^ (k + 1) := by rw [Nat.pow_succ]

/-- S3 (recursion counts, non-strict): for every recursion depth `k`, `4^k ≤ 7^k ≤ 8^k`. -/
theorem s3_recursion_counts_le (k : Nat) : 4 ^ k ≤ 7 ^ k ∧ 7 ^ k ≤ 8 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h47, h78⟩
    constructor
    · calc
        4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
        _ ≤ 7 ^ k * 4 := Nat.mul_le_mul_right 4 h47
        _ ≤ 7 ^ k * 7 := Nat.mul_le_mul_left (7 ^ k) (by decide)
        _ = 7 ^ (k + 1) := (Nat.pow_succ 7 k).symm
    · calc
        7 ^ (k + 1) = 7 ^ k * 7 := Nat.pow_succ 7 k
        _ ≤ 8 ^ k * 7 := Nat.mul_le_mul_right 7 h78
        _ ≤ 8 ^ k * 8 := Nat.mul_le_mul_left (8 ^ k) (by decide)
        _ = 8 ^ (k + 1) := (Nat.pow_succ 8 k).symm

/-- S3 (recursion counts, strict): for every `k ≥ 1`, `4^k < 7^k < 8^k`. -/
theorem s3_recursion_counts_strict (k : Nat) (hk : 1 ≤ k) : 4 ^ k < 7 ^ k ∧ 7 ^ k < 8 ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    have hle := s3_recursion_counts_le m
    have h4pos : 0 < 4 ^ m := Nat.pow_pos (by decide)
    have h7pos : 0 < 7 ^ m := Nat.pow_pos (by decide)
    constructor
    · calc
        4 ^ (m + 1) = 4 ^ m * 4 := Nat.pow_succ 4 m
        _ < 4 ^ m * 7 := Nat.mul_lt_mul_of_pos_left (by decide) h4pos
        _ ≤ 7 ^ m * 7 := Nat.mul_le_mul_right 7 hle.1
        _ = 7 ^ (m + 1) := (Nat.pow_succ 7 m).symm
    · calc
        7 ^ (m + 1) = 7 ^ m * 7 := Nat.pow_succ 7 m
        _ < 7 ^ m * 8 := Nat.mul_lt_mul_of_pos_left (by decide) h7pos
        _ ≤ 8 ^ m * 8 := Nat.mul_le_mul_right 8 hle.2
        _ = 8 ^ (m + 1) := (Nat.pow_succ 8 m).symm

/-! ============================================================================
  Step S4: Common clock <=> every triangle closes, and triangle factorisation
  ============================================================================

  CLAIM (S4):
  A common clock exists if and only if every triangle of pair relations closes
  (the pair data is flat). When a common clock exists, the cyclic triangle sum
  factorises into a product of three single sums.
  No common clock <=> some triangle fails to close.

  CAUTION (see the counterexamples to the Clock Theorem in the note):
  "a common clock exists" is NOT equivalent to "zero excess". The excess is a
  property of the three-way LAW on independently varied pair arrays, whatever
  the curvature of any one state; counterexamples exist in both directions.
  The factorisation below is for arrays that are pure clock ratios.

  WHAT LEAN PROVES HERE (for ALL sizes `n : Nat`, over `Rat`):
  - `s4_common_clock_iff_triangles_close`: for any `n × n` rational array `X`
    with all entries nonzero, `HasCommonClock X ↔ TrianglesClose X`.
  - `s4_triangle_product_one_iff_triangles_close`: for any `n × n` rational
    array `X` with all entries nonzero, `(∀ i j k, X i j * X j k * X k i = 1)`
    is also equivalent to `TrianglesClose X` (and hence to `HasCommonClock X`).
  - `s4_triangleSum_factorises_outer`: for ANY `n : Nat` and outer-product
    arrays `X i j = u i * u' j`, `Y j k = v j * v' k`, `Z k i = w k * w' i`,
    `triangleSum X Y Z = (∑_i w' i * u i) * (∑_j u' j * v j) * (∑_k v' k * w k)`.
  - `s4_triangleSum_factorises_clocks`: for ANY `n : Nat` and three flat arrays
    with common clocks `u, v, w` (`X i j = u i / u j`, etc.),
    `triangleSum X Y Z = (∑_j v j / u j) * (∑_k w k / v k) * (∑_i u i / w i)`.
  - `s4_nonflat_example_n3`: an explicit `3 × 3` nonzero array `nonFlatExample3`
    where diagonal entries are 1 and reverse pairs are reciprocals, yet the
    triangle `(0, 1, 2)` has product `1/2 ≠ 1`, no common clock exists, and
    `triangleSum` equals `57/2` instead of the flat value `27`.

  WHAT LEAN DOES NOT PROVE HERE:
  - It models multiplicative phases as nonzero rationals (`Rat`), not complex
    unit phases `e^{i t}` (the algebraic equivalence and factorisation identity
    hold identically in any field; over `Rat`, `q^3 = 1` uniquely forces `q = 1`).
  - It does not prove that 3D turbulence produces non-flat pair data with
    independently variable amplitudes on `Re` labels.
-/

/-- An `n × n` rational array `X` has a common clock if `X i j = u i / u j` for a nowhere-zero `u`. -/
def HasCommonClock {n : Nat} (X : Fin n → Fin n → Rat) : Prop :=
  ∃ u : Fin n → Rat, (∀ i, u i ≠ 0) ∧ ∀ i j, X i j = u i / u j

/-- Every triangle closes (flat pair data): `X i i = 1` and `X i j * X j k = X i k`. -/
def TrianglesClose {n : Nat} (X : Fin n → Fin n → Rat) : Prop :=
  (∀ i, X i i = 1) ∧ ∀ i j k, X i j * X j k = X i k

/-- The cyclic triangle sum `∑_{i,j,k} X i j * Y j k * Z k i` over `Fin n`. -/
def triangleSum {n : Nat} (X Y Z : Fin n → Fin n → Rat) : Rat :=
  finSumQ n (fun i => finSumQ n (fun j => finSumQ n (fun k => X i j * Y j k * Z k i)))

/-- S4 (key equivalence): for any `n × n` rational array with all entries nonzero, a common clock
    exists if and only if every triangle closes. -/
theorem s4_common_clock_iff_triangles_close (n : Nat) (X : Fin n → Fin n → Rat)
    (hXnz : ∀ i j, X i j ≠ 0) :
    HasCommonClock X ↔ TrianglesClose X := by
  constructor
  · rintro ⟨u, hu, hX⟩
    constructor
    · intro i
      rw [hX i i]
      have hui : u i ≠ 0 := hu i
      grind
    · intro i j k
      rw [hX i j, hX j k, hX i k]
      have huj : u j ≠ 0 := hu j
      have huk : u k ≠ 0 := hu k
      grind
  · rintro ⟨hdiag, htri⟩
    cases n with
    | zero =>
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m =>
      let u : Fin (m + 1) → Rat := fun i => X i 0
      refine ⟨u, fun i => hXnz i 0, ?_⟩
      intro i j
      have hmul : X i j * u j = u i := htri i j 0
      have huj : u j ≠ 0 := hXnz j 0
      grind

/-- Over `Rat`, the only cube root of unity is `1`. -/
private theorem rat_cube_eq_one {q : Rat} (h : q * q * q = 1) : q = 1 := by
  have hfac : (q - 1) * (q * q + q + 1) = 0 := by grind
  rcases Rat.mul_eq_zero.mp hfac with h1 | h2
  · grind
  · exfalso
    have hsq : (0 : Rat) ≤ (q + 1 / 2) * (q + 1 / 2) := by
      by_cases hsign : (0 : Rat) ≤ q + 1 / 2
      · exact Rat.mul_nonneg hsign hsign
      · have hneg : (0 : Rat) ≤ -(q + 1 / 2) := by grind
        have hmul := Rat.mul_nonneg hneg hneg
        have heq : (-(q + 1 / 2)) * (-(q + 1 / 2)) = (q + 1 / 2) * (q + 1 / 2) := by grind
        rw [heq] at hmul; exact hmul
    have hid : q * q + q + 1 = (q + 1 / 2) * (q + 1 / 2) + 3 / 4 := by grind
    grind

/-- S4 (cycle-product form): over nonzero rationals, every cyclic triangle product equals 1
    if and only if every triangle closes (`X_ii = 1` and `X_ij * X_jk = X_ik`). -/
theorem s4_triangle_product_one_iff_triangles_close (n : Nat) (X : Fin n → Fin n → Rat)
    (hXnz : ∀ i j, X i j ≠ 0) :
    (∀ i j k, X i j * X j k * X k i = 1) ↔ TrianglesClose X := by
  constructor
  · intro hprod
    have hdiag : ∀ i, X i i = 1 := fun i => rat_cube_eq_one (hprod i i i)
    have hinv : ∀ i k, X k i * X i k = 1 := by
      intro i k
      have h := hprod k i k
      rw [hdiag k] at h
      grind
    refine ⟨hdiag, ?_⟩
    intro i j k
    have h1 := hprod i j k
    have h2 := hinv i k
    have hki : X k i ≠ 0 := hXnz k i
    grind
  · rintro ⟨hdiag, htri⟩ i j k
    rw [htri i j k, htri i k i, hdiag i]

/-- S4 (outer-product factorisation, general `n`): when `X = u ⊗ u'`, `Y = v ⊗ v'`, `Z = w ⊗ w'`,
    the cyclic triangle sum factorises into a product of three single sums. -/
theorem s4_triangleSum_factorises_outer (n : Nat)
    (u u' v v' w w' : Fin n → Rat) :
    triangleSum (fun i j => u i * u' j) (fun j k => v j * v' k) (fun k i => w k * w' i) =
      finSumQ n (fun i => w' i * u i) *
      finSumQ n (fun j => u' j * v j) *
      finSumQ n (fun k => v' k * w k) := by
  unfold triangleSum
  let S_i : Rat := finSumQ n (fun i => w' i * u i)
  let S_j : Rat := finSumQ n (fun j => u' j * v j)
  let S_k : Rat := finSumQ n (fun k => v' k * w k)
  have hinner : ∀ i j : Fin n,
      finSumQ n (fun k => (u i * u' j) * (v j * v' k) * (w k * w' i)) =
        ((w' i * u i) * (u' j * v j)) * S_k := by
    intro i j
    calc
      finSumQ n (fun k => (u i * u' j) * (v j * v' k) * (w k * w' i))
          = finSumQ n (fun k => ((w' i * u i) * (u' j * v j)) * (v' k * w k)) := by
            apply finSumQ_congr; intro k; grind
      _ = ((w' i * u i) * (u' j * v j)) * S_k := finSumQ_mul_left n _ _
  have hmid : ∀ i : Fin n,
      finSumQ n (fun j => finSumQ n (fun k => (u i * u' j) * (v j * v' k) * (w k * w' i))) =
        (w' i * u i) * (S_j * S_k) := by
    intro i
    calc
      finSumQ n (fun j => finSumQ n (fun k => (u i * u' j) * (v j * v' k) * (w k * w' i)))
          = finSumQ n (fun j => ((w' i * u i) * (u' j * v j)) * S_k) := by
            apply finSumQ_congr; intro j; exact hinner i j
      _ = finSumQ n (fun j => (w' i * u i) * (u' j * v j)) * S_k := finSumQ_mul_right n _ S_k
      _ = ((w' i * u i) * S_j) * S_k := by rw [finSumQ_mul_left]
      _ = (w' i * u i) * (S_j * S_k) := by grind
  calc
    finSumQ n (fun i => finSumQ n (fun j => finSumQ n (fun k => (u i * u' j) * (v j * v' k) * (w k * w' i))))
        = finSumQ n (fun i => (w' i * u i) * (S_j * S_k)) := by
          apply finSumQ_congr; intro i; exact hmid i
    _ = S_i * (S_j * S_k) := finSumQ_mul_right n _ (S_j * S_k)
    _ = S_i * S_j * S_k := by grind

/-- S4 (common-clock factorisation, general `n`): when three arrays `X, Y, Z` each have a common clock
    `u, v, w` (`X i j = u i / u j`, etc.), their cyclic triangle sum factorises into
    `(∑_j v_j / u_j) * (∑_k w_k / v_k) * (∑_i u_i / w_i)`. -/
theorem s4_triangleSum_factorises_clocks (n : Nat)
    (X Y Z : Fin n → Fin n → Rat)
    (u v w : Fin n → Rat)
    (hX : ∀ i j, X i j = u i / u j)
    (hY : ∀ j k, Y j k = v j / v k)
    (hZ : ∀ k i, Z k i = w k / w i) :
    triangleSum X Y Z =
      finSumQ n (fun j => v j / u j) *
      finSumQ n (fun k => w k / v k) *
      finSumQ n (fun i => u i / w i) := by
  have hX' : X = fun i j => u i * (u j)⁻¹ := by
    funext i j; rw [hX i j, Rat.div_def]
  have hY' : Y = fun j k => v j * (v k)⁻¹ := by
    funext j k; rw [hY j k, Rat.div_def]
  have hZ' : Z = fun k i => w k * (w i)⁻¹ := by
    funext k i; rw [hZ k i, Rat.div_def]
  rw [hX', hY', hZ', s4_triangleSum_factorises_outer]
  have hi : finSumQ n (fun i => (w i)⁻¹ * u i) = finSumQ n (fun i => u i / w i) := by
    apply finSumQ_congr; intro i; rw [Rat.div_def, Rat.mul_comm]
  have hj : finSumQ n (fun j => (u j)⁻¹ * v j) = finSumQ n (fun j => v j / u j) := by
    apply finSumQ_congr; intro j; rw [Rat.div_def, Rat.mul_comm]
  have hk : finSumQ n (fun k => (v k)⁻¹ * w k) = finSumQ n (fun k => w k / v k) := by
    apply finSumQ_congr; intro k; rw [Rat.div_def, Rat.mul_comm]
  rw [hi, hj, hk]
  grind

/-- Explicit 3-clock non-flat counterexample:
    diagonal is 1, pairs `(0,1)` and `(1,2)` have ratio 1, but pair `(0,2)` has ratio 2
    (and `(2,0)` has ratio `1/2`). Every entry is nonzero and `X j i = (X i j)⁻¹`,
    yet the triangle `(0, 1, 2)` does not close. -/
def nonFlatExample3 : Fin 3 → Fin 3 → Rat := fun i j =>
  if i.val = 0 ∧ j.val = 2 then 2
  else if i.val = 2 ∧ j.val = 0 then 1 / 2
  else 1

/-- S4 (non-flat counterexample): `nonFlatExample3` has all entries nonzero, fails triangle closure,
    has no common clock, has triangle product `1/2 ≠ 1`, and its triangle sum is `57/2 ≠ 27`
    (the value forced by any common clock when `X = Y = Z`). -/
theorem s4_nonflat_example_n3 :
    (∀ i j, nonFlatExample3 i j ≠ 0) ∧
    nonFlatExample3 0 1 * nonFlatExample3 1 2 * nonFlatExample3 2 0 = 1 / 2 ∧
    ¬ TrianglesClose nonFlatExample3 ∧
    ¬ HasCommonClock nonFlatExample3 ∧
    triangleSum nonFlatExample3 nonFlatExample3 nonFlatExample3 = 57 / 2 ∧
    (∀ u : Fin 3 → Rat, (∀ i, u i ≠ 0) →
      triangleSum (fun i j => u i / u j) (fun i j => u i / u j) (fun i j => u i / u j) = 27) := by
  have hnz : ∀ i j, nonFlatExample3 i j ≠ 0 := by
    intro i j
    unfold nonFlatExample3
    split
    · grind
    · split <;> grind
  have hprod : nonFlatExample3 0 1 * nonFlatExample3 1 2 * nonFlatExample3 2 0 = 1 / 2 := by
    unfold nonFlatExample3; simp
  have hnot_tri : ¬ TrianglesClose nonFlatExample3 := by
    rintro ⟨_, htri⟩
    have h012 := htri 0 1 2
    unfold nonFlatExample3 at h012
    simp at h012
  have hnot_clk : ¬ HasCommonClock nonFlatExample3 := by
    intro hc
    exact hnot_tri ((s4_common_clock_iff_triangles_close 3 nonFlatExample3 hnz).mp hc)
  have htsum : triangleSum nonFlatExample3 nonFlatExample3 nonFlatExample3 = 57 / 2 := by
    unfold triangleSum
    simp only [finSumQ, nonFlatExample3, Fin.val_zero, Fin.val_succ]
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, and_false, and_true, and_self, ite_true, ite_false]
    grind
  have hflat27 : ∀ u : Fin 3 → Rat, (∀ i, u i ≠ 0) →
      triangleSum (fun i j => u i / u j) (fun i j => u i / u j) (fun i j => u i / u j) = 27 := by
    intro u hu
    rw [s4_triangleSum_factorises_clocks 3 _ _ _ u u u (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]
    have hsum3 : finSumQ 3 (fun i => u i / u i) = 3 := by
      have h1 : ∀ i : Fin 3, u i / u i = 1 := fun i => by
        have hui := hu i; grind
      rw [finSumQ_congr 3 _ (fun _ => 1) h1]
      simp only [finSumQ]; grind
    rw [hsum3]
    grind
  exact ⟨hnz, hprod, hnot_tri, hnot_clk, htsum, hflat27⟩

/-! ============================================================================
  Step S5: Viscosity synchronises — Kolmogorov scaling and tripod contact
  ============================================================================

  CLAIM (S5):
  Viscosity synchronises eddies where the viscous rate meets the turnover rate.
  Under Kolmogorov scaling (`δu_ℓ ~ U (ℓ/L)^h` with constant flux `3h = 1`),
  that scale is the Kolmogorov length `η`: `3/4` per direction, `9/4` in the
  3D volume, tripod arms `3/8`, and tripod contact `4κ/3 = 1` iff `h = 1/3`.

  WHAT LEAN PROVES HERE (exact `Rat` arithmetic):
  - `s5_constant_flux_h`: `3 * h = 1 ↔ h = 1/3`.
  - `s5_kolmogorov_exponents`: from `3 * h = 1`, derives `h = 1/3`, local
    Reynolds exponent `1 + h = 4/3`, cutoff exponent `κ = 1/(1+h) = 3/4`,
    volume exponent `3κ = 9/4`, equal tripod arm `κ/2 = 3/8`, and tripod price
    `D(3/8, 3/8, 3/8) = 1`.
  - `s5_tripod_price_eq_contact`: for any `h > -1`, equal arms `a = κ/2` give
    exact tripod price `D(κ/2, κ/2, κ/2) = 4κ/3`.
  - `s5_contact_iff_kolmogorov`: for any `h > -1`, `4κ/3 = 1 ↔ h = 1/3`.
  - `s5_tripod_contact_iff_kolmogorov`: for any `h > -1`,
    `D(κ/2, κ/2, κ/2) = 1 ↔ h = 1/3`.

  WHAT LEAN DOES NOT PROVE HERE:
  - It does not derive the similarity ansatz `δu_ℓ ~ U(ℓ/L)^h`, constant flux
    `3h = 1`, or the axis-to-wire tripod arm assignment `a_i = κ/2` from the
    3D Navier–Stokes equations (all three are physical/dictionary hypotheses).
-/

/-- Cutoff exponent `κ(h) = 1 / (1 + h)` from balancing viscous and turnover rates. -/
def kolmogorovKappa (h : Rat) : Rat := 1 / (1 + h)

/-- Local Reynolds number exponent `1 + h` in `Re_ℓ ~ (ℓ / η)^{1 + h}`. -/
def localReExp (h : Rat) : Rat := 1 + h

/-- Three-dimensional volume box-count exponent `3 * κ(h)`. -/
def volumeExp (h : Rat) : Rat := 3 * kolmogorovKappa h

/-- Isotropic tripod arm `κ(h) / 2` under the axis-to-wire assignment. -/
def tripodArm (h : Rat) : Rat := kolmogorovKappa h / 2

/-- Tripod price `D(a, b, c) = (a + b + c) - (1/a + 1/b + 1/c)^(-1)` over `Rat`. -/
def tripodPrice (a b c : Rat) : Rat :=
  (a + b + c) - (1 / a + 1 / b + 1 / c)⁻¹

/-- Equal-arm contact value `4 * κ(h) / 3`. -/
def contactValue (h : Rat) : Rat := 4 * kolmogorovKappa h / 3

/-- S5 (constant flux): `3h = 1` if and only if `h = 1/3`. -/
theorem s5_constant_flux_h (h : Rat) : 3 * h = 1 ↔ h = 1 / 3 := by
  grind

/-- S5 (Kolmogorov exponents): under constant flux `3h = 1`, the local Reynolds exponent is `4/3`,
    the cutoff exponent is `3/4` per direction, the 3D volume exponent is `9/4`, each tripod arm
    is `3/8`, and the tripod price reaches contact value `1`. -/
theorem s5_kolmogorov_exponents (h : Rat) (hflux : 3 * h = 1) :
    h = 1 / 3 ∧
    localReExp h = 4 / 3 ∧
    kolmogorovKappa h = 3 / 4 ∧
    volumeExp h = 9 / 4 ∧
    tripodArm h = 3 / 8 ∧
    tripodPrice (tripodArm h) (tripodArm h) (tripodArm h) = 1 := by
  have hh : h = 1 / 3 := (s5_constant_flux_h h).mp hflux
  rw [hh]
  simp only [localReExp, volumeExp, tripodArm, tripodPrice, kolmogorovKappa]
  grind

/-- Helper: equal nonzero arms `a` have tripod price `8 * a / 3`. -/
private theorem tripodPrice_equal_arms (a : Rat) (ha : a ≠ 0) :
    tripodPrice a a a = 8 * a / 3 := by
  unfold tripodPrice
  have hrec : 1 / a + 1 / a + 1 / a = 3 / a := by grind
  rw [hrec]
  have h3a0 : 3 / a ≠ 0 := by grind
  have hinv : (3 / a)⁻¹ = a / 3 := by
    have hmul : (3 / a) * (a / 3) = 1 := by grind
    grind
  rw [hinv]
  grind

/-- S5 (tripod price formula): for every `h > -1`, equal arms `κ(h)/2` have tripod price `4κ(h)/3`. -/
theorem s5_tripod_price_eq_contact (h : Rat) (hh : -1 < h) :
    tripodPrice (tripodArm h) (tripodArm h) (tripodArm h) = contactValue h := by
  have h1h : 0 < 1 + h := by grind
  have h1h0 : 1 + h ≠ 0 := Rat.ne_of_gt h1h
  have ha : tripodArm h ≠ 0 := by
    unfold tripodArm kolmogorovKappa
    grind
  rw [tripodPrice_equal_arms (tripodArm h) ha]
  unfold tripodArm contactValue kolmogorovKappa
  grind

/-- S5 (contact equivalence): for every `h > -1`, `4 * κ(h) / 3 = 1` if and only if `h = 1/3`. -/
theorem s5_contact_iff_kolmogorov (h : Rat) (hh : -1 < h) :
    contactValue h = 1 ↔ h = 1 / 3 := by
  have h1h0 : 1 + h ≠ 0 := Rat.ne_of_gt (by grind)
  unfold contactValue kolmogorovKappa
  constructor
  · intro hc
    have hmul : 4 = 3 * (1 + h) := by grind
    grind
  · intro heq
    rw [heq]; grind

/-- S5 (tripod contact equivalence): for every `h > -1`, equal arms `κ(h)/2` attain tripod contact
    price `1` if and only if `h = 1/3`. -/
theorem s5_tripod_contact_iff_kolmogorov (h : Rat) (hh : -1 < h) :
    tripodPrice (tripodArm h) (tripodArm h) (tripodArm h) = 1 ↔ h = 1 / 3 := by
  rw [s5_tripod_price_eq_contact h hh, s5_contact_iff_kolmogorov h hh]

/-! ============================================================================
  Step S6: Conditional conclusion — assembling the whole argument
  ============================================================================

  CLAIM (S6 — CONDITIONAL):
  With `n = Re` labels (label exponent 1), content carried on pairs (cut
  exponent 2), non-flat pair data (no common clock), and OpenAI's result
  `omega = 9/4`, the whole costs `Re^(9/4)` against cuts `Re^2`, leaving
  an irreducible excess exponent `1/4`.

  STATUS — CONDITIONAL:
  Every field of `WholeHypotheses` is a PREMISE or EXTERNAL INPUT, NOT derived
  from the 3D Navier–Stokes equations in this file:
  - `labelExp_eq_one`: PREMISE (`n = Re^1`; matches `T_ν / T_L = Re`, not
    derived as an independent-clock count from Navier–Stokes).
  - `pairExp_eq_two` & `cut_from_pairs`: PREMISE (independent pair probes on
    `n` labels give cut rank `Θ(n^2)`).
  - `omega_eq_nine_fourths`: ESTABLISHED INPUT (OpenAI's result `omega = 9/4`).
  - `whole_from_omega`: PREMISE (the observable contains a matrix-multiplication
    restriction of side `n`, so registration costs `n^omega`).
  - `nonFlat_no_common_clock`: PREMISE / WITNESS (pair relations do not collapse
    to a common clock).

  WHAT LEAN PROVES HERE:
  - `s6_conditional_whole_cost`: given any `H : WholeHypotheses`, the whole cost
    exponent is `9/4`, the cut exponent is `2`, the excess is `1/4`, the whole
    strictly exceeds every cut (`2 < 9/4`), and the witness array fails triangle
    closure (via Step S4).
  - `s6_canonical_hypotheses`: `WholeHypotheses` is inhabited (consistent),
    witnessed by `nonFlatExample3` from Step S4.
-/

/-- Conditional hypotheses assembling Steps S1–S5 into the `9/4` vs `2` cost conclusion.
    All exponent identifications and non-flatness assumptions are explicit premises, not
    derived from the fluid equations. -/
structure WholeHypotheses where
  /-- Scaling exponent of the label count `n ~ Re^labelExp`. -/
  labelExp : Rat
  /-- Scaling exponent of the pair space `n^2 ~ Re^pairExp`. -/
  pairExp : Rat
  /-- Matrix multiplication exponent `omega` (external input: OpenAI's `9/4`). -/
  omega : Rat
  /-- Scaling exponent of a single one-leg cut. -/
  cutExp : Rat
  /-- Scaling exponent of a separated-product record reproducing the whole. -/
  wholeCostExp : Rat
  /-- PREMISE: label count scales linearly with `Re`. -/
  labelExp_eq_one : labelExp = 1
  /-- PREMISE: content lives on ordered pairs of labels (`n^2`). -/
  pairExp_eq_two : pairExp = 2 * labelExp
  /-- ESTABLISHED INPUT: OpenAI's result `omega = 9/4`. -/
  omega_eq_nine_fourths : omega = 9 / 4
  /-- PREMISE: each cut sees the pair space. -/
  cut_from_pairs : cutExp = pairExp
  /-- PREMISE: reproducing the non-flat whole costs `n^omega`. -/
  whole_from_omega : wholeCostExp = omega * labelExp
  /-- Side length of an explicit non-flat pair-data witness. -/
  nonFlatSize : Nat
  /-- Witness array of nonzero pair relations. -/
  nonFlatArray : Fin nonFlatSize → Fin nonFlatSize → Rat
  /-- All entries of the witness array are nonzero. -/
  nonFlat_nonzero : ∀ i j, nonFlatArray i j ≠ 0
  /-- PREMISE: the witness pair data has no common clock. -/
  nonFlat_no_common_clock : ¬ HasCommonClock nonFlatArray

/-- S6 (conditional conclusion): under `WholeHypotheses`, the whole costs exponent `9/4` against
    cut exponent `2`, giving excess `1/4 > 0`, and the non-flat witness fails triangle closure. -/
theorem s6_conditional_whole_cost (H : WholeHypotheses) :
    H.wholeCostExp = 9 / 4 ∧
    H.cutExp = 2 ∧
    H.wholeCostExp - H.cutExp = 1 / 4 ∧
    H.cutExp < H.wholeCostExp ∧
    ¬ TrianglesClose H.nonFlatArray := by
  have hwhole : H.wholeCostExp = 9 / 4 := by
    rw [H.whole_from_omega, H.omega_eq_nine_fourths, H.labelExp_eq_one]; grind
  have hcut : H.cutExp = 2 := by
    rw [H.cut_from_pairs, H.pairExp_eq_two, H.labelExp_eq_one]; grind
  have hexcess : H.wholeCostExp - H.cutExp = 1 / 4 := by
    rw [hwhole, hcut]; grind
  have hlt : H.cutExp < H.wholeCostExp := by
    rw [hwhole, hcut]; grind
  have hnot_tri : ¬ TrianglesClose H.nonFlatArray := by
    intro htri
    exact H.nonFlat_no_common_clock
      ((s4_common_clock_iff_triangles_close H.nonFlatSize H.nonFlatArray H.nonFlat_nonzero).mpr htri)
  exact ⟨hwhole, hcut, hexcess, hlt, hnot_tri⟩

/-- S6 (consistency witness): `WholeHypotheses` is satisfiable using `nonFlatExample3` from Step S4. -/
def s6_canonical_hypotheses : WholeHypotheses :=
  { labelExp := 1
    pairExp := 2
    omega := 9 / 4
    cutExp := 2
    wholeCostExp := 9 / 4
    labelExp_eq_one := rfl
    pairExp_eq_two := by grind
    omega_eq_nine_fourths := rfl
    cut_from_pairs := rfl
    whole_from_omega := by grind
    nonFlatSize := 3
    nonFlatArray := nonFlatExample3
    nonFlat_nonzero := s4_nonflat_example_n3.1
    nonFlat_no_common_clock := s4_nonflat_example_n3.2.2.2.1 }

/-- S6 (instantiation): the canonical hypotheses yield the exact `9/4`, `2`, `1/4` conclusion. -/
theorem s6_canonical_conclusion :
    s6_canonical_hypotheses.wholeCostExp = 9 / 4 ∧
    s6_canonical_hypotheses.cutExp = 2 ∧
    s6_canonical_hypotheses.wholeCostExp - s6_canonical_hypotheses.cutExp = 1 / 4 ∧
    s6_canonical_hypotheses.cutExp < s6_canonical_hypotheses.wholeCostExp ∧
    ¬ TrianglesClose s6_canonical_hypotheses.nonFlatArray :=
  s6_conditional_whole_cost s6_canonical_hypotheses

end Chain

#print axioms Chain.s1_same_cut_ranks_T2_D4
#print axioms Chain.s1_different_wholes_slices
#print axioms Chain.s2_D4_rank_le_four
#print axioms Chain.s2_T2_not_rank_le_four
#print axioms Chain.s2_T2_not_restriction_of_D4
#print axioms Chain.s3_naive_length
#print axioms Chain.s3_naive_reproduces
#print axioms Chain.s3_strassen_length
#print axioms Chain.s3_strassen_reproduces
#print axioms Chain.s3_exponent_order
#print axioms Chain.s3_side_powers
#print axioms Chain.s3_recursion_counts_le
#print axioms Chain.s3_recursion_counts_strict
#print axioms Chain.s4_common_clock_iff_triangles_close
#print axioms Chain.s4_triangle_product_one_iff_triangles_close
#print axioms Chain.s4_triangleSum_factorises_outer
#print axioms Chain.s4_triangleSum_factorises_clocks
#print axioms Chain.s4_nonflat_example_n3
#print axioms Chain.s5_constant_flux_h
#print axioms Chain.s5_kolmogorov_exponents
#print axioms Chain.s5_tripod_price_eq_contact
#print axioms Chain.s5_contact_iff_kolmogorov
#print axioms Chain.s5_tripod_contact_iff_kolmogorov
#print axioms Chain.s6_conditional_whole_cost
#print axioms Chain.s6_canonical_conclusion

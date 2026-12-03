/-!
  The clock theorem: core Lean 4 formalization (stdlib only, no Mathlib,
  no unproved placeholders, no user-declared axioms, no `native_decide`).

  Sections:
  A. Gauge criterion on trilinear monomials `X_{i1 j1} Y_{i2 j2} Z_{i3 j3}` (general `n`):
     invariance under every clock shift iff the integer weight vector (out-degree minus in-degree)
     vanishes; complete classification of balanced monomials into 3 loops, 2-cycle + loop, or
     distinct directed triangle; off-diagonal restriction leaves only the two distinct triangles.
  B. Counts (general `n`):
     exact count of invariant monomials on `(Fin n)^6` equals
     `n^3 + 3 n^2 (n - 1) + 2 n (n - 1) (n - 2)`;
     exact classification into 16 orbits (`5 + 9 + 2`) under simultaneous relabelling `S_n` for `n ≥ 3`.
  C. Block restriction (general `m`, `n` with `3 m ≤ n`):
     restricting `X` to `I × J`, `Y` to `J × K`, `Z` to `K × I` makes the forward distinct-triangle
     sum equal the `m × m` matrix multiplication trilinear form, kills the reverse orientation,
     and kills every loop or two-cycle invariant identically.
  D. Counterexamples (general `M, q > 0` and general `n`):
     1. `M` cells with `q` ticks: independent cyclic shifts and cell permutations leave
        `∑_{i,a} u_{ia} v_{ia} w_{ia}` invariant, and it equals the diagonal tensor `D_{Mq}`.
     2. Rank-1 ("pure timestamp difference") arrays `X_ij = u_i ubar_j`, `Y_jk = v_j vbar_k`,
        `Z_ki = w_k wbar_i`: `∑_{i,j,k} X_ij Y_jk Z_ki` factorises as
        `(ubar · v)(vbar · w)(wbar · u)`.
  E. All-distinct loop tensor (general `n`):
     the three entrywise coefficient identities `(4, 0, 0)` and the exact entrywise identity
     `4 D(i,j,k) = (n - 2) - ∑_t (s - 2 e_t)_i (s - 2 e_t)_j (s - 2 e_t)_k`.
  F. Slot arithmetic as rational-exponent identities over `Rat`:
     `T_ν/T_L = R^1`, `T_L/τ_η = R^(1/2)`, `T_ν/τ_η = R^(3/2)`, cost exponents `(9/4) * {1, 1/2, 3/2}`,
     and excess `9/4 - 2 = 1/4`.
-/

namespace ClockTheorem

/-! ## Finite sums over `Nat` and `Int`, and permutations on `Fin n` -/

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def finSumZ : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + finSumZ n (fun j => f j.succ)

/-- Finite sum of a `Nat`-valued function over `Fin n`. -/
def finSumN : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + finSumN n (fun j => f j.succ)

/-- Congruence for `finSumZ`. -/
private theorem finSumZ_congr (n : Nat) (f g : Fin n → Int) (h : ∀ j, f j = g j) :
    finSumZ n f = finSumZ n g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- If every summand of `finSumZ` is zero, the sum is zero. -/
private theorem finSumZ_eq_zero (n : Nat) (f : Fin n → Int) (h : ∀ j, f j = 0) :
    finSumZ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumZ, ih _ (fun j => h j.succ), h 0, Int.add_zero]

/-- `finSumZ` distributes over pointwise addition. -/
private theorem finSumZ_add (n : Nat) (f g : Fin n → Int) :
    finSumZ n (fun j => f j + g j) = finSumZ n f + finSumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumZ, finSumZ, finSumZ, ih]; omega

/-- `finSumZ` distributes over pointwise subtraction. -/
private theorem finSumZ_sub (n : Nat) (f g : Fin n → Int) :
    finSumZ n (fun j => f j - g j) = finSumZ n f - finSumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumZ, finSumZ, finSumZ, ih]; omega

/-- Factoring a left scalar out of `finSumZ`. -/
private theorem finSumZ_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSumZ n (fun j => c * f j) = c * finSumZ n f := by
  induction n with
  | zero => simp [finSumZ]
  | succ n ih => rw [finSumZ, finSumZ, ih]; grind

/-- Factoring a right scalar out of `finSumZ`. -/
private theorem finSumZ_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSumZ n (fun j => f j * c) = finSumZ n f * c := by
  induction n with
  | zero => simp [finSumZ]
  | succ n ih => rw [finSumZ, finSumZ, ih]; grind

/-- Sum of a constant integer `c` over `Fin n` is `(n : Int) * c`. -/
private theorem finSumZ_const (n : Nat) (c : Int) :
    finSumZ n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSumZ]
  | succ n ih =>
    rw [finSumZ, ih]
    grind

/-- A `finSumZ` supported at a single index equals its value there. -/
private theorem finSumZ_single {n : Nat} (k : Fin n) (f : Fin n → Int)
    (h : ∀ j : Fin n, j ≠ k → f j = 0) :
    finSumZ n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      rw [finSumZ]
      have htail : finSumZ n (fun j => f j.succ) = 0 :=
        finSumZ_eq_zero n _ (fun j => h j.succ (Fin.succ_ne_zero j))
      rw [htail, Int.add_zero]
    | succ k' =>
      rw [finSumZ]
      have h0 : f 0 = 0 := h 0 (Fin.succ_ne_zero k').symm
      rw [h0, Int.zero_add]
      exact ih k' (fun j => f j.succ) (fun j hj => h j.succ (fun heq => hj (Fin.succ_inj.mp heq)))

/-- Kronecker-delta sum `∑_v (if k = v then 1 else 0) * s v = s k`. -/
private theorem finSumZ_delta_mul {n : Nat} (k : Fin n) (s : Fin n → Int) :
    finSumZ n (fun v => (if k = v then (1 : Int) else 0) * s v) = s k := by
  rw [finSumZ_single k]
  · simp
  · intro j hj
    have hne : ¬ (k = j) := Ne.symm hj
    simp [hne]

/-- Kronecker-delta sum `∑_t (if t = k then 1 else 0) = 1`. -/
private theorem finSumZ_delta_left {n : Nat} (k : Fin n) :
    finSumZ n (fun t => if t = k then (1 : Int) else 0) = 1 := by
  rw [finSumZ_single k]
  · simp
  · intro j hj; simp [hj]

/-- Product of two Kronecker deltas summed over `Fin n`. -/
private theorem finSumZ_delta2 {n : Nat} (a b : Fin n) :
    finSumZ n (fun t => (if t = a then (1 : Int) else 0) * (if t = b then (1 : Int) else 0)) =
      if a = b then 1 else 0 := by
  rw [finSumZ_single a]
  · by_cases hab : a = b <;> simp [hab]
  · intro j hj; simp [hj]

/-- Product of three Kronecker deltas summed over `Fin n`. -/
private theorem finSumZ_delta3 {n : Nat} (a b c : Fin n) :
    finSumZ n (fun t =>
      (if t = a then (1 : Int) else 0) *
      (if t = b then (1 : Int) else 0) *
      (if t = c then (1 : Int) else 0)) =
      if a = b ∧ b = c then 1 else 0 := by
  rw [finSumZ_single a]
  · by_cases hab : a = b
    · by_cases hbc : b = c
      · rw [hab, hbc]; simp
      · rw [hab]; simp [hbc]
    · simp [hab]
  · intro j hj; simp [hj]

/-- Congruence for `finSumN`. -/
private theorem finSumN_congr (n : Nat) (f g : Fin n → Nat) (h : ∀ j, f j = g j) :
    finSumN n f = finSumN n g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- If every summand of `finSumN` is zero, the sum is zero. -/
private theorem finSumN_eq_zero (n : Nat) (f : Fin n → Nat) (h : ∀ j, f j = 0) :
    finSumN n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumN, ih _ (fun j => h j.succ), h 0, Nat.add_zero]

/-- `finSumN` distributes over pointwise addition. -/
private theorem finSumN_add (n : Nat) (f g : Fin n → Nat) :
    finSumN n (fun j => f j + g j) = finSumN n f + finSumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumN, finSumN, finSumN, ih]; omega

/-- Sum of a constant natural number `c` over `Fin n` is `n * c`. -/
private theorem finSumN_const (n c : Nat) :
    finSumN n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSumN]
  | succ n ih =>
    rw [finSumN, ih, Nat.succ_mul]
    omega

/-- A `finSumN` supported at a single index equals its value there. -/
private theorem finSumN_single {n : Nat} (k : Fin n) (f : Fin n → Nat)
    (h : ∀ j : Fin n, j ≠ k → f j = 0) :
    finSumN n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      rw [finSumN]
      have htail : finSumN n (fun j => f j.succ) = 0 :=
        finSumN_eq_zero n _ (fun j => h j.succ (Fin.succ_ne_zero j))
      rw [htail, Nat.add_zero]
    | succ k' =>
      rw [finSumN]
      have h0 : f 0 = 0 := h 0 (Fin.succ_ne_zero k').symm
      rw [h0, Nat.zero_add]
      exact ih k' (fun j => f j.succ) (fun j hj => h j.succ (fun heq => hj (Fin.succ_inj.mp heq)))

/-- Number of elements of `Fin n` satisfying a decidable predicate. -/
private theorem finSumN_eq_val {n : Nat} (a : Fin n) (c : Nat) :
    finSumN n (fun x => if x = a then c else 0) = c := by
  rw [finSumN_single a]
  · simp
  · intro j hj; simp [hj]

/-- Number of elements of `Fin n` unequal to `a`, weighted by `c`, is `(n - 1) * c`. -/
private theorem finSumN_ne_val {n : Nat} (a : Fin n) (c : Nat) :
    finSumN n (fun x => if x ≠ a then c else 0) = (n - 1) * c := by
  have hsum : finSumN n (fun x => (if x ≠ a then c else 0) + (if x = a then c else 0)) = n * c := by
    rw [finSumN_congr n _ (fun _ => c) (fun x => by by_cases hx : x = a <;> simp [hx])]
    exact finSumN_const n c
  rw [finSumN_add, finSumN_eq_val] at hsum
  have hpos : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)
  have hmul : (n - 1) * c + c = n * c := by
    calc (n - 1) * c + c = (n - 1) * c + 1 * c := by simp
      _ = (n - 1 + 1) * c := by rw [Nat.add_mul]
      _ = n * c := by rw [Nat.sub_add_cancel hpos]
  omega

/-- Number of elements of `Fin n` distinct from two distinct elements `a ≠ b`, weighted by `c`, is `(n - 2) * c`. -/
private theorem finSumN_ne2_val {n : Nat} (a b : Fin n) (hab : a ≠ b) (c : Nat) :
    finSumN n (fun x => if x ≠ a ∧ x ≠ b then c else 0) = (n - 2) * c := by
  have hsum :
      finSumN n (fun x => (if x ≠ a ∧ x ≠ b then c else 0) +
        ((if x = a then c else 0) + (if x = b then c else 0))) = n * c := by
    rw [finSumN_congr n _ (fun _ => c) (fun x => by
      by_cases hxa : x = a
      · subst hxa; simp [hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hxa]
        · simp [hxa, hxb])]
    exact finSumN_const n c
  rw [finSumN_add, finSumN_add, finSumN_eq_val, finSumN_eq_val] at hsum
  have h2 : 2 ≤ n := by
    have ha := a.isLt
    have hb := b.isLt
    have hval : a.val ≠ b.val := fun h => hab (Fin.ext h)
    omega
  have hmul : (n - 2) * c + (c + c) = n * c := by
    calc (n - 2) * c + (c + c) = (n - 2) * c + 2 * c := by omega
      _ = (n - 2 + 2) * c := by rw [Nat.add_mul]
      _ = n * c := by rw [Nat.sub_add_cancel h2]
  omega

/-- Order-preserving injection `Fin m → Fin (m + 1)` omitting index `p`. -/
def skipIdx {m : Nat} (p : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  if j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

/-- `skipIdx p` never hits `p`. -/
private theorem skipIdx_ne {m : Nat} (p : Fin (m + 1)) (j : Fin m) : skipIdx p j ≠ p := by
  intro h
  have hv := congrArg Fin.val h
  unfold skipIdx at hv
  by_cases hlt : j.val < p.val
  · rw [ite_eq_left hlt] at hv; dsimp at hv; omega
  · rw [ite_eq_right hlt] at hv; dsimp at hv; omega

/-- `skipIdx p` is injective. -/
private theorem skipIdx_inj {m : Nat} (p : Fin (m + 1)) {j1 j2 : Fin m}
    (h : skipIdx p j1 = skipIdx p j2) : j1 = j2 := by
  have hv := congrArg Fin.val h
  unfold skipIdx at hv
  apply Fin.ext
  by_cases h1 : j1.val < p.val <;> by_cases h2 : j2.val < p.val
  · rw [ite_eq_left h1, ite_eq_left h2] at hv; dsimp at hv; omega
  · rw [ite_eq_left h1, ite_eq_right h2] at hv; dsimp at hv; omega
  · rw [ite_eq_right h1, ite_eq_left h2] at hv; dsimp at hv; omega
  · rw [ite_eq_right h1, ite_eq_right h2] at hv; dsimp at hv; omega

/-- Splitting `finSumZ (m + 1)` into the term at `p` plus the sum over `skipIdx p`. -/
private theorem finSumZ_skip_split : ∀ (m : Nat) (p : Fin (m + 1)) (f : Fin (m + 1) → Int),
    finSumZ (m + 1) f = f p + finSumZ m (fun j => f (skipIdx p j)) := by
  intro m
  induction m with
  | zero =>
    intro p f
    have hp : p = 0 := Fin.ext (by omega)
    rw [hp]; simp [finSumZ]
  | succ m ihm =>
    intro p f
    cases p using Fin.cases with
    | zero =>
      rw [finSumZ]
      congr 1
    | succ p' =>
      rw [finSumZ, ihm p' (fun j => f j.succ), finSumZ]
      have h0 : skipIdx p'.succ (0 : Fin (m + 1)) = 0 := by
        apply Fin.ext; simp [skipIdx]
      have hsucc : ∀ j : Fin m, skipIdx p'.succ j.succ = (skipIdx p' j).succ := by
        intro j
        apply Fin.ext
        simp only [skipIdx, Fin.val_succ]
        split <;> split <;> simp_all
      rw [h0]
      have htail : finSumZ m (fun j => f (skipIdx p'.succ j.succ)) =
          finSumZ m (fun j => f (skipIdx p' j).succ) := by
        apply finSumZ_congr; intro j; rw [hsucc j]
      rw [htail]
      omega

/-- A permutation (bijection) of `Fin n`. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

/-- Permutations are injective. -/
theorem injective {n : Nat} (σ : Perm n) {x y : Fin n} (h : σ.toFun x = σ.toFun y) : x = y := by
  have h1 := congrArg σ.invFun h
  rw [σ.left_inv, σ.left_inv] at h1
  exact h1

/-- Identity permutation. -/
def id (n : Nat) : Perm n where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of two permutations (`(τ.comp σ).toFun x = τ.toFun (σ.toFun x)`). -/
def comp {n : Nat} (τ σ : Perm n) : Perm n where
  toFun := fun x => τ.toFun (σ.toFun x)
  invFun := fun x => σ.invFun (τ.invFun x)
  left_inv := fun x => by simp [τ.left_inv, σ.left_inv]
  right_inv := fun x => by simp [σ.right_inv, τ.right_inv]

/-- Transposition swapping `a` and `b` in `Fin n`. -/
def swap {n : Nat} (a b : Fin n) : Perm n where
  toFun := fun x => if x = a then b else if x = b then a else x
  invFun := fun x => if x = a then b else if x = b then a else x
  left_inv := fun x => by
    by_cases hxa : x = a
    · subst hxa
      by_cases hab : x = b
      · subst hab; simp
      · simp [Ne.symm hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]
  right_inv := fun x => by
    by_cases hxa : x = a
    · subst hxa
      by_cases hab : x = b
      · subst hab; simp
      · simp [Ne.symm hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]

/-- `swap a b` maps `a` to `b`. -/
theorem swap_left {n : Nat} (a b : Fin n) : (swap a b).toFun a = b := by
  simp [swap]

/-- `swap a b` maps `b` to `a`. -/
theorem swap_right {n : Nat} (a b : Fin n) : (swap a b).toFun b = a := by
  by_cases h : b = a
  · subst h; simp [swap]
  · simp [swap, h]

/-- `swap a b` fixes every element distinct from `a` and `b`. -/
theorem swap_other {n : Nat} (a b x : Fin n) (ha : x ≠ a) (hb : x ≠ b) :
    (swap a b).toFun x = x := by
  simp [swap, ha, hb]

/-- Cyclic shift by `s` on `Fin q` (for `0 < q`). -/
def cyclicShift {q : Nat} (hq : 0 < q) (s : Fin q) : Perm q where
  toFun := fun a => ⟨(a.val + s.val) % q, Nat.mod_lt _ hq⟩
  invFun := fun a => ⟨(a.val + (q - s.val)) % q, Nat.mod_lt _ hq⟩
  left_inv := fun a => by
    apply Fin.ext
    change ((a.val + s.val) % q + (q - s.val)) % q = a.val
    have hs : s.val < q := s.isLt
    have ha : a.val < q := a.isLt
    have h1 : ((a.val + s.val) % q + (q - s.val)) % q = (a.val + s.val + (q - s.val)) % q := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : a.val + s.val + (q - s.val) = a.val + q := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  right_inv := fun a => by
    apply Fin.ext
    change ((a.val + (q - s.val)) % q + s.val) % q = a.val
    have hs : s.val < q := s.isLt
    have ha : a.val < q := a.isLt
    have h1 : ((a.val + (q - s.val)) % q + s.val) % q = (a.val + (q - s.val) + s.val) % q := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : a.val + (q - s.val) + s.val = a.val + q := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Sending any 1 element `a` to `a'` via a permutation. -/
theorem exists_map1 {n : Nat} (a a' : Fin n) : ∃ σ : Perm n, σ.toFun a = a' :=
  ⟨swap a a', swap_left a a'⟩

/-- Sending any 2 distinct elements `(a, b)` to any 2 distinct elements `(a', b')`. -/
theorem exists_map2 {n : Nat} (a b a' b' : Fin n) (h : a ≠ b) (h' : a' ≠ b') :
    ∃ σ : Perm n, σ.toFun a = a' ∧ σ.toFun b = b' := by
  let σ1 := swap a a'
  let b1 := σ1.toFun b
  have hb1 : b1 ≠ a' := by
    intro heq
    have hba : b = a := σ1.injective (by
      change b1 = (swap a a').toFun a
      rw [heq, swap_left])
    exact h hba.symm
  let σ2 := swap b1 b'
  refine ⟨σ2.comp σ1, ?_, ?_⟩
  · change (swap b1 b').toFun ((swap a a').toFun a) = a'
    rw [swap_left, swap_other b1 b' a' hb1.symm h']
  · change (swap b1 b').toFun b1 = b'
    exact swap_left b1 b'

/-- Sending any 3 pairwise distinct elements `(a, b, c)` to any 3 pairwise distinct `(a', b', c')`. -/
theorem exists_map3 {n : Nat} (a b c a' b' c' : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hab' : a' ≠ b') (hbc' : b' ≠ c') (hca' : c' ≠ a') :
    ∃ σ : Perm n, σ.toFun a = a' ∧ σ.toFun b = b' ∧ σ.toFun c = c' := by
  obtain ⟨σ12, ha, hb⟩ := exists_map2 a b a' b' hab hab'
  let c1 := σ12.toFun c
  have hc1a : c1 ≠ a' := by
    intro heq
    have h1 : σ12.toFun c = σ12.toFun a := heq.trans ha.symm
    exact hca (σ12.injective h1)
  have hc1b : c1 ≠ b' := by
    intro heq
    have h1 : σ12.toFun b = σ12.toFun c := hb.trans heq.symm
    exact hbc (σ12.injective h1)
  let σ3 := swap c1 c'
  refine ⟨σ3.comp σ12, ?_, ?_, ?_⟩
  · change (swap c1 c').toFun (σ12.toFun a) = a'
    rw [ha, swap_other c1 c' a' hc1a.symm hca'.symm]
  · change (swap c1 c').toFun (σ12.toFun b) = b'
    rw [hb, swap_other c1 c' b' hc1b.symm hbc']
  · change (swap c1 c').toFun c1 = c'
    exact swap_left c1 c'

end Perm

/-- Removing `0` from the codomain of `σ : Perm (m + 1)` and `p = σ⁻¹(0)` from the domain
    induces a permutation `Perm m`. -/
private def removeZeroPerm {m : Nat} (σ : Perm (m + 1)) : Perm m :=
  let p := σ.invFun 0
  { toFun := fun j =>
      let y := σ.toFun (skipIdx p j)
      have hy : y.val ≠ 0 := by
        intro hz
        have hy0 : y = 0 := Fin.ext hz
        have h1 : skipIdx p j = p := σ.injective (by
          change y = σ.toFun (σ.invFun 0)
          rw [hy0, σ.right_inv])
        exact skipIdx_ne p j h1
      ⟨y.val - 1, by omega⟩
    invFun := fun k =>
      let x := σ.invFun k.succ
      have hxp : x ≠ p := by
        intro heq
        have h1 : k.succ = 0 := by
          have := congrArg σ.toFun heq
          rw [σ.right_inv, σ.right_inv] at this
          exact this
        exact Fin.succ_ne_zero k h1
      if hlt : x.val < p.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩
    left_inv := fun j => by
      dsimp only
      have hne : (σ.toFun (skipIdx p j)).val ≠ 0 := by
        intro hz
        have hy0 : σ.toFun (skipIdx p j) = 0 := Fin.ext hz
        exact skipIdx_ne p j (σ.injective (by rw [hy0, σ.right_inv]))
      have hsucc : (⟨(σ.toFun (skipIdx p j)).val - 1, by omega⟩ : Fin m).succ =
          σ.toFun (skipIdx p j) := by
        apply Fin.ext; simp only [Fin.val_succ]; omega
      apply Fin.ext
      have hinv : σ.invFun ((⟨(σ.toFun (skipIdx p j)).val - 1, by omega⟩ : Fin m).succ) = skipIdx p j := by
        rw [hsucc, σ.left_inv]
      by_cases hj : j.val < p.val
      · have hsk : (skipIdx p j).val = j.val := by simp [skipIdx, hj]
        have hlt : (σ.invFun ((⟨(σ.toFun (skipIdx p j)).val - 1, by omega⟩ : Fin m).succ)).val < p.val := by
          rw [hinv, hsk]; exact hj
        rw [dite_eq_left hlt]
        change (σ.invFun _).val = j.val
        rw [hinv, hsk]
      · have hsk : (skipIdx p j).val = j.val + 1 := by simp [skipIdx, hj]
        have hnot : ¬ ((σ.invFun ((⟨(σ.toFun (skipIdx p j)).val - 1, by omega⟩ : Fin m).succ)).val < p.val) := by
          rw [hinv, hsk]; omega
        rw [dite_eq_right hnot]
        change (σ.invFun _).val - 1 = j.val
        rw [hinv, hsk]; omega
    right_inv := fun k => by
      dsimp only
      let x := σ.invFun k.succ
      have hxp : x ≠ p := by
        intro heq
        have h1 : k.succ = 0 := by
          have := congrArg σ.toFun heq
          rw [σ.right_inv, σ.right_inv] at this
          exact this
        exact Fin.succ_ne_zero k h1
      have hsk_eq : skipIdx p (if hlt : x.val < p.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩) = x := by
        apply Fin.ext
        by_cases hlt : x.val < p.val
        · simp [skipIdx, hlt]
        · have hgt : p.val < x.val := by
            have hne_val : x.val ≠ p.val := fun h => hxp (Fin.ext h)
            omega
          have hnot : ¬ (x.val - 1 < p.val) := by omega
          simp [skipIdx, hlt, hnot]
          omega
      apply Fin.ext
      change (σ.toFun (skipIdx p (if hlt : x.val < p.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩))).val - 1 = k.val
      rw [hsk_eq]
      have hkx : σ.toFun x = k.succ := σ.right_inv k.succ
      rw [hkx]
      simp }

/-- Reindexing a finite integer sum by any permutation preserves the sum. -/
theorem finSumZ_perm : ∀ {n : Nat} (σ : Perm n) (f : Fin n → Int),
    finSumZ n (fun j => f (σ.toFun j)) = finSumZ n f := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro σ f
    let p := σ.invFun 0
    rw [finSumZ_skip_split m p (fun j => f (σ.toFun j))]
    have h0 : f (σ.toFun p) = f 0 := by
      dsimp only [p]; rw [σ.right_inv]
    rw [h0, finSumZ]
    congr 1
    let σ' := removeZeroPerm σ
    have htail : ∀ j : Fin m, f (σ.toFun (skipIdx p j)) = f (σ'.toFun j).succ := by
      intro j
      congr 1
      apply Fin.ext
      have hne : (σ.toFun (skipIdx p j)).val ≠ 0 := by
        intro hz
        have hy0 : σ.toFun (skipIdx p j) = 0 := Fin.ext hz
        exact skipIdx_ne p j (σ.injective (by rw [hy0, σ.right_inv]))
      change (σ.toFun (skipIdx p j)).val = ((σ.toFun (skipIdx p j)).val - 1) + 1
      omega
    rw [finSumZ_congr m _ _ htail]
    exact ih σ' (fun j => f j.succ)

/-! ## A. Gauge criterion and classification of balanced monomials (general `n`) -/

/-- A tridegree-`(1, 1, 1)` monomial `X_{i1 j1} Y_{i2 j2} Z_{i3 j3}` on `n × n` arrays. -/
structure Monomial3 (n : Nat) where
  i1 : Fin n
  j1 : Fin n
  i2 : Fin n
  j2 : Fin n
  i3 : Fin n
  j3 : Fin n
  deriving DecidableEq

/-- Out-degree of vertex `v` in the 3-edge directed multigraph of `m`. -/
def outDeg {n : Nat} (m : Monomial3 n) (v : Fin n) : Int :=
  (if m.i1 = v then 1 else 0) + (if m.i2 = v then 1 else 0) + (if m.i3 = v then 1 else 0)

/-- In-degree of vertex `v` in the 3-edge directed multigraph of `m`. -/
def inDeg {n : Nat} (m : Monomial3 n) (v : Fin n) : Int :=
  (if m.j1 = v then 1 else 0) + (if m.j2 = v then 1 else 0) + (if m.j3 = v then 1 else 0)

/-- Weight vector entry `outDeg(v) - inDeg(v)` at vertex `v`. -/
def weightVec {n : Nat} (m : Monomial3 n) (v : Fin n) : Int :=
  outDeg m v - inDeg m v

/-- Total phase shift `(s_{i1} - s_{j1}) + (s_{i2} - s_{j2}) + (s_{i3} - s_{j3})` under clock shift `s`. -/
def phaseShift {n : Nat} (m : Monomial3 n) (s : Fin n → Int) : Int :=
  (s m.i1 - s m.j1) + (s m.i2 - s m.j2) + (s m.i3 - s m.j3)

/-- A monomial is balanced iff its weight vector vanishes at every vertex. -/
def IsBalanced {n : Nat} (m : Monomial3 n) : Prop :=
  ∀ v : Fin n, weightVec m v = 0

/-- A monomial is off-diagonal iff all three factors lie off the diagonal (`i_r ≠ j_r`). -/
def IsOffDiag {n : Nat} (m : Monomial3 n) : Prop :=
  m.i1 ≠ m.j1 ∧ m.i2 ≠ m.j2 ∧ m.i3 ≠ m.j3

/-- Forward distinct-triangle orientation: `X_{ij} Y_{jk} Z_{ki}` with `i, j, k` pairwise distinct. -/
def IsTrianglePlus {n : Nat} (m : Monomial3 n) : Prop :=
  m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j2 ∧ m.j2 ≠ m.i1 ∧ m.i2 = m.j1 ∧ m.i3 = m.j2 ∧ m.j3 = m.i1

/-- Reverse distinct-triangle orientation: `X_{ij} Z_{jk} Y_{ki}` with `i, j, k` pairwise distinct. -/
def IsTriangleMinus {n : Nat} (m : Monomial3 n) : Prop :=
  m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j3 ∧ m.j3 ≠ m.i1 ∧ m.i3 = m.j1 ∧ m.i2 = m.j3 ∧ m.j2 = m.i1

/-- Three-loop pattern: `X_{ii} Y_{jj} Z_{kk}`. -/
def IsThreeLoops {n : Nat} (m : Monomial3 n) : Prop :=
  m.i1 = m.j1 ∧ m.i2 = m.j2 ∧ m.i3 = m.j3

/-- Two-cycle on `(X, Y)` plus loop on `Z`: `X_{ij} Y_{ji} Z_{kk}` with `i ≠ j`. -/
def IsTwoCycleXY {n : Nat} (m : Monomial3 n) : Prop :=
  m.i1 ≠ m.j1 ∧ m.i2 = m.j1 ∧ m.j2 = m.i1 ∧ m.i3 = m.j3

/-- Two-cycle on `(X, Z)` plus loop on `Y`: `X_{ij} Y_{kk} Z_{ji}` with `i ≠ j`. -/
def IsTwoCycleXZ {n : Nat} (m : Monomial3 n) : Prop :=
  m.i1 ≠ m.j1 ∧ m.i3 = m.j1 ∧ m.j3 = m.i1 ∧ m.i2 = m.j2

/-- Two-cycle on `(Y, Z)` plus loop on `X`: `X_{kk} Y_{ij} Z_{ji}` with `i ≠ j`. -/
def IsTwoCycleYZ {n : Nat} (m : Monomial3 n) : Prop :=
  m.i2 ≠ m.j2 ∧ m.i3 = m.j2 ∧ m.j3 = m.i2 ∧ m.i1 = m.j1

/-- A1 (weight pairing): for any clock shift `s : Fin n → Int`, `phaseShift m s = ∑_v weightVec m v * s v`. -/
theorem phaseShift_eq_dot_weight {n : Nat} (m : Monomial3 n) (s : Fin n → Int) :
    phaseShift m s = finSumZ n (fun v => weightVec m v * s v) := by
  have h1 : finSumZ n (fun v => weightVec m v * s v) =
      finSumZ n (fun v => outDeg m v * s v) - finSumZ n (fun v => inDeg m v * s v) := by
    rw [← finSumZ_sub]
    apply finSumZ_congr; intro v; unfold weightVec; grind
  have hout : finSumZ n (fun v => outDeg m v * s v) = s m.i1 + s m.i2 + s m.i3 := by
    have hsplit : finSumZ n (fun v => outDeg m v * s v) =
        finSumZ n (fun v => (if m.i1 = v then (1 : Int) else 0) * s v) +
        finSumZ n (fun v => (if m.i2 = v then (1 : Int) else 0) * s v) +
        finSumZ n (fun v => (if m.i3 = v then (1 : Int) else 0) * s v) := by
      rw [← finSumZ_add, ← finSumZ_add]
      apply finSumZ_congr; intro v; unfold outDeg; grind
    rw [hsplit, finSumZ_delta_mul, finSumZ_delta_mul, finSumZ_delta_mul]
  have hin : finSumZ n (fun v => inDeg m v * s v) = s m.j1 + s m.j2 + s m.j3 := by
    have hsplit : finSumZ n (fun v => inDeg m v * s v) =
        finSumZ n (fun v => (if m.j1 = v then (1 : Int) else 0) * s v) +
        finSumZ n (fun v => (if m.j2 = v then (1 : Int) else 0) * s v) +
        finSumZ n (fun v => (if m.j3 = v then (1 : Int) else 0) * s v) := by
      rw [← finSumZ_add, ← finSumZ_add]
      apply finSumZ_congr; intro v; unfold inDeg; grind
    rw [hsplit, finSumZ_delta_mul, finSumZ_delta_mul, finSumZ_delta_mul]
  rw [h1, hout, hin]
  unfold phaseShift
  omega

/-- A1 (gauge criterion, general `n`): a trilinear monomial is invariant under every clock shift
    `s : Fin n → Int` if and only if its weight vector vanishes everywhere (equivalently, every
    vertex has equal out- and in-degree). -/
theorem gauge_invariant_iff_weight_zero {n : Nat} (m : Monomial3 n) :
    (∀ s : Fin n → Int, phaseShift m s = 0) ↔ IsBalanced m := by
  constructor
  · intro hinv v
    let ev : Fin n → Int := fun u => if u = v then 1 else 0
    have h0 := hinv ev
    rw [phaseShift_eq_dot_weight] at h0
    rw [finSumZ_single v] at h0
    · simpa [ev] using h0
    · intro j hj; simp [ev, hj]
  · intro hbal s
    rw [phaseShift_eq_dot_weight]
    apply finSumZ_eq_zero
    intro v
    rw [hbal v]
    simp

/-- A1 (degree form): vanishing weight vector is equivalent to equal out-degree and in-degree at every vertex. -/
theorem isBalanced_iff_outDeg_eq_inDeg {n : Nat} (m : Monomial3 n) :
    IsBalanced m ↔ ∀ v : Fin n, outDeg m v = inDeg m v := by
  constructor
  · intro h v; have hv := h v; unfold weightVec at hv; omega
  · intro h v; unfold weightVec; have hv := h v; omega

/-- Helper: checking `weightVec m v = 0` at a single vertex given `IsBalanced m`. -/
private theorem weightVec_eq_zero_at {n : Nat} {m : Monomial3 n} (h : IsBalanced m) (v : Fin n) :
    (if m.i1 = v then (1 : Int) else 0) + (if m.i2 = v then 1 else 0) + (if m.i3 = v then 1 else 0) =
    (if m.j1 = v then (1 : Int) else 0) + (if m.j2 = v then 1 else 0) + (if m.j3 = v then 1 else 0) := by
  have hv := h v
  unfold weightVec outDeg inDeg at hv
  omega

/-- A2 (off-diagonal classification, general `n`): on off-diagonal arrays (`i_r ≠ j_r`),
    a monomial is balanced iff it is one of the two distinct-triangle orientations
    `X_{ij} Y_{jk} Z_{ki}` or `X_{ij} Z_{jk} Y_{ki}`. -/
theorem offDiag_balanced_iff_triangles {n : Nat} (m : Monomial3 n) (hoff : IsOffDiag m) :
    IsBalanced m ↔ IsTrianglePlus m ∨ IsTriangleMinus m := by
  rcases hoff with ⟨h1, h2, h3⟩
  constructor
  · intro hbal
    have hw_j1 := weightVec_eq_zero_at hbal m.j1
    by_cases hi2_j1 : m.i2 = m.j1
    · -- Forward orientation case: i2 = j1
      have hj2_ne_j1 : m.j2 ≠ m.j1 := by rw [← hi2_j1]; exact Ne.symm h2
      have hj2_ne_i1 : m.j2 ≠ m.i1 := by
        intro heq
        have hw_i3 := weightVec_eq_zero_at hbal m.i3
        rw [hi2_j1, heq] at hw_i3
        by_cases hi3_i1 : m.i3 = m.i1
        · rw [hi3_i1] at hw_i3 h3
          simp [Ne.symm h1, Ne.symm h3] at hw_i3
        · by_cases hi3_j1 : m.i3 = m.j1
          · rw [hi3_j1] at hw_i3 h3
            simp [h1, Ne.symm h3] at hw_i3
          · simp [Ne.symm hi3_i1, Ne.symm hi3_j1, Ne.symm h3] at hw_i3
      have hw_j2 := weightVec_eq_zero_at hbal m.j2
      have hi3_j2 : m.i3 = m.j2 := by
        apply Classical.byContradiction
        intro hne
        simp [hi2_j1, Ne.symm hj2_ne_i1, Ne.symm hj2_ne_j1, hne] at hw_j2
        split at hw_j2 <;> omega
      have hw_i1 := weightVec_eq_zero_at hbal m.i1
      have hj3_i1 : m.j3 = m.i1 := by
        apply Classical.byContradiction
        intro hne
        simp [hi2_j1, hi3_j2, Ne.symm h1, hj2_ne_i1, hne] at hw_i1
      exact Or.inl ⟨h1, Ne.symm hj2_ne_j1, hj2_ne_i1, hi2_j1, hi3_j2, hj3_i1⟩
    · -- Reverse orientation case: must have i3 = j1
      have hi3_j1 : m.i3 = m.j1 := by
        apply Classical.byContradiction
        intro hne
        simp [h1, hi2_j1, hne] at hw_j1
        split at hw_j1 <;> split at hw_j1 <;> omega
      have hj3_ne_j1 : m.j3 ≠ m.j1 := by rw [← hi3_j1]; exact Ne.symm h3
      have hj3_ne_i1 : m.j3 ≠ m.i1 := by
        intro heq
        have hw_i2 := weightVec_eq_zero_at hbal m.i2
        rw [hi3_j1, heq] at hw_i2
        by_cases hi2_i1 : m.i2 = m.i1
        · rw [hi2_i1] at hw_i2 h2
          simp [Ne.symm h1, Ne.symm h2] at hw_i2
        · simp [Ne.symm hi2_i1, Ne.symm hi2_j1, Ne.symm h2] at hw_i2
      have hw_j3 := weightVec_eq_zero_at hbal m.j3
      have hi2_j3 : m.i2 = m.j3 := by
        apply Classical.byContradiction
        intro hne
        simp [hi3_j1, Ne.symm hj3_ne_i1, Ne.symm hj3_ne_j1, hne] at hw_j3
        split at hw_j3 <;> omega
      have hw_i1 := weightVec_eq_zero_at hbal m.i1
      have hj2_i1 : m.j2 = m.i1 := by
        apply Classical.byContradiction
        intro hne
        simp [hi3_j1, hi2_j3, Ne.symm h1, hj3_ne_i1, hne] at hw_i1
      exact Or.inr ⟨h1, Ne.symm hj3_ne_j1, hj3_ne_i1, hi3_j1, hi2_j3, hj2_i1⟩
  · intro htri v
    rcases htri with ⟨_, _, _, hi2, hi3, hj3⟩ | ⟨_, _, _, hi3, hi2, hj2⟩
    · unfold weightVec outDeg inDeg; rw [hi2, hi3, hj3]; omega
    · unfold weightVec outDeg inDeg; rw [hi3, hi2, hj2]; omega

/-- The two triangle orientations are mutually disjoint. -/
theorem triangle_orientations_disjoint {n : Nat} (m : Monomial3 n) :
    ¬ (IsTrianglePlus m ∧ IsTriangleMinus m) := by
  rintro ⟨⟨_, _, hne, _, _, _⟩, ⟨_, _, _, _, _, hj2⟩⟩
  exact hne hj2

/-- Complete classification of balanced monomials on full arrays (general `n`):
    every balanced monomial is either three loops, a two-cycle plus a loop (3 choices of loop leg),
    or a distinct directed triangle (2 orientations). -/
theorem balanced_iff_classes {n : Nat} (m : Monomial3 n) :
    IsBalanced m ↔
      IsThreeLoops m ∨
      IsTwoCycleXY m ∨ IsTwoCycleXZ m ∨ IsTwoCycleYZ m ∨
      IsTrianglePlus m ∨ IsTriangleMinus m := by
  constructor
  · intro hbal
    by_cases h1 : m.i1 = m.j1
    · by_cases h2 : m.i2 = m.j2
      · have h3 : m.i3 = m.j3 := by
          have hw := weightVec_eq_zero_at hbal m.i3
          rw [h1, h2] at hw
          apply Classical.byContradiction
          intro hne
          simp [Ne.symm hne] at hw
          omega
        exact Or.inl ⟨h1, h2, h3⟩
      · have hw_i2 := weightVec_eq_zero_at hbal m.i2
        have hw_j2 := weightVec_eq_zero_at hbal m.j2
        have hj3_i2 : m.j3 = m.i2 := by
          apply Classical.byContradiction
          intro hne
          rw [h1] at hw_i2
          simp [Ne.symm h2, hne] at hw_i2
          split at hw_i2 <;> omega
        have hi3_j2 : m.i3 = m.j2 := by
          apply Classical.byContradiction
          intro hne
          rw [h1] at hw_j2
          simp [h2, hne] at hw_j2
          split at hw_j2 <;> omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hi3_j2, hj3_i2, h1⟩)))
    · by_cases h2 : m.i2 = m.j2
      · have hw_i1 := weightVec_eq_zero_at hbal m.i1
        have hw_j1 := weightVec_eq_zero_at hbal m.j1
        have hj3_i1 : m.j3 = m.i1 := by
          apply Classical.byContradiction
          intro hne
          rw [h2] at hw_i1
          simp [Ne.symm h1, hne] at hw_i1
          split at hw_i1 <;> omega
        have hi3_j1 : m.i3 = m.j1 := by
          apply Classical.byContradiction
          intro hne
          rw [h2] at hw_j1
          simp [h1, hne] at hw_j1
          split at hw_j1 <;> omega
        exact Or.inr (Or.inr (Or.inl ⟨h1, hi3_j1, hj3_i1, h2⟩))
      · by_cases h3 : m.i3 = m.j3
        · have hw_i1 := weightVec_eq_zero_at hbal m.i1
          have hw_j1 := weightVec_eq_zero_at hbal m.j1
          have hj2_i1 : m.j2 = m.i1 := by
            apply Classical.byContradiction
            intro hne
            rw [h3] at hw_i1
            simp [Ne.symm h1, hne] at hw_i1
            split at hw_i1 <;> omega
          have hi2_j1 : m.i2 = m.j1 := by
            apply Classical.byContradiction
            intro hne
            rw [h3] at hw_j1
            simp [h1, hne] at hw_j1
            split at hw_j1 <;> omega
          exact Or.inr (Or.inl ⟨h1, hi2_j1, hj2_i1, h3⟩)
        · rcases (offDiag_balanced_iff_triangles m ⟨h1, h2, h3⟩).mp hbal with hp | hm
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm))))
  · intro h v
    unfold weightVec outDeg inDeg
    rcases h with ⟨h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩ |
                  ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩
    · rw [h1, h2, h3]; omega
    · rw [h1, h2, h3]; omega
    · rw [h1, h2, h3]; omega
    · rw [h1, h2, h3]; omega
    · rw [h1, h2, h3]; omega
    · rw [h1, h2, h3]; omega

/-! ## B. Exact counts and 16 `S_n`-orbits (general `n`) -/

/-- Decidable check for `IsBalanced`: a monomial is balanced iff its weight vanishes at all 6 endpoints. -/
def isBalancedBool {n : Nat} (m : Monomial3 n) : Bool :=
  decide (weightVec m m.i1 = 0 ∧ weightVec m m.j1 = 0 ∧
          weightVec m m.i2 = 0 ∧ weightVec m m.j2 = 0 ∧
          weightVec m m.i3 = 0 ∧ weightVec m m.j3 = 0)

/-- `isBalancedBool m = true` is equivalent to `IsBalanced m` for every `n`. -/
theorem isBalancedBool_eq_true_iff {n : Nat} (m : Monomial3 n) :
    isBalancedBool m = true ↔ IsBalanced m := by
  unfold isBalancedBool
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ v
    by_cases e1 : m.i1 = v; · rw [← e1]; exact h1
    by_cases e2 : m.j1 = v; · rw [← e2]; exact h2
    by_cases e3 : m.i2 = v; · rw [← e3]; exact h3
    by_cases e4 : m.j2 = v; · rw [← e4]; exact h4
    by_cases e5 : m.i3 = v; · rw [← e5]; exact h5
    by_cases e6 : m.j3 = v; · rw [← e6]; exact h6
    unfold weightVec outDeg inDeg
    simp [e1, e2, e3, e4, e5, e6]
  · intro h
    exact ⟨h m.i1, h m.j1, h m.i2, h m.j2, h m.i3, h m.j3⟩

/-- Sum a `Nat`-valued indicator over all `(Fin n)^6` trilinear monomials. -/
def sumOverMonomials (n : Nat) (f : Monomial3 n → Nat) : Nat :=
  finSumN n (fun i1 => finSumN n (fun j1 => finSumN n (fun i2 =>
  finSumN n (fun j2 => finSumN n (fun i3 => finSumN n (fun j3 =>
    f ⟨i1, j1, i2, j2, i3, j3⟩))))))

/-- Exact count of all clock-invariant monomials on `(Fin n)^6`. -/
def countBalanced (n : Nat) : Nat :=
  sumOverMonomials n (fun m => if isBalancedBool m then 1 else 0)

/-- Exact count of all clock-invariant off-diagonal monomials on `(Fin n)^6`. -/
def countOffDiagBalanced (n : Nat) : Nat :=
  sumOverMonomials n (fun m =>
    if isBalancedBool m && decide (m.i1 ≠ m.j1 ∧ m.i2 ≠ m.j2 ∧ m.i3 ≠ m.j3) then 1 else 0)

private theorem sumOverMonomials_add (n : Nat) (f g : Monomial3 n → Nat) :
    sumOverMonomials n (fun m => f m + g m) = sumOverMonomials n f + sumOverMonomials n g := by
  unfold sumOverMonomials
  simp only [finSumN_add]

private theorem sumOverMonomials_congr (n : Nat) (f g : Monomial3 n → Nat)
    (h : ∀ m, f m = g m) : sumOverMonomials n f = sumOverMonomials n g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem count_threeLoops (n : Nat) :
    sumOverMonomials n (fun m => if m.i1 = m.j1 ∧ m.i2 = m.j2 ∧ m.i3 = m.j3 then 1 else 0) =
      n ^ 3 := by
  unfold sumOverMonomials
  have hstep : ∀ i1 j1 i2 j2 i3 : Fin n,
      finSumN n (fun j3 => if i1 = j1 ∧ i2 = j2 ∧ i3 = j3 then 1 else 0) =
        if i1 = j1 ∧ i2 = j2 then 1 else 0 := by
    intro i1 j1 i2 j2 i3
    by_cases h12 : i1 = j1 ∧ i2 = j2
    · rw [ite_eq_left h12]
      rw [finSumN_congr n _ (fun j3 => if j3 = i3 then 1 else 0) (fun j3 => by
        by_cases h : j3 = i3
        · subst h; simp [h12]
        · simp [h12, h, Ne.symm h])]
      exact finSumN_eq_val i3 1
    · rw [ite_eq_right h12]
      exact finSumN_eq_zero n _ (fun j3 => by
        rw [ite_eq_right]; intro h; exact h12 ⟨h.1, h.2.1⟩)
  simp only [hstep]
  have hstep2 : ∀ i1 j1 i2 j2 : Fin n,
      finSumN n (fun _ : Fin n => if i1 = j1 ∧ i2 = j2 then 1 else 0) =
        if i1 = j1 ∧ i2 = j2 then n else 0 := by
    intro i1 j1 i2 j2
    rw [finSumN_const]
    by_cases h : i1 = j1 ∧ i2 = j2 <;> simp [h]
  simp only [hstep2]
  have hstep3 : ∀ i1 j1 i2 : Fin n,
      finSumN n (fun j2 => if i1 = j1 ∧ i2 = j2 then n else 0) =
        if i1 = j1 then n else 0 := by
    intro i1 j1 i2
    by_cases h1 : i1 = j1
    · rw [ite_eq_left h1]
      rw [finSumN_congr n _ (fun j2 => if j2 = i2 then n else 0) (fun j2 => by
        by_cases h : j2 = i2
        · subst h; simp [h1]
        · simp [h1, h, Ne.symm h])]
      exact finSumN_eq_val i2 n
    · rw [ite_eq_right h1]
      exact finSumN_eq_zero n _ (fun j2 => by simp [h1])
  simp only [hstep3]
  have hstep4 : ∀ i1 j1 : Fin n,
      finSumN n (fun _ : Fin n => if i1 = j1 then n else 0) =
        if i1 = j1 then n * n else 0 := by
    intro i1 j1
    rw [finSumN_const]
    by_cases h : i1 = j1 <;> simp [h]
  simp only [hstep4]
  have hstep5 : ∀ i1 : Fin n,
      finSumN n (fun j1 => if i1 = j1 then n * n else 0) = n * n := by
    intro i1
    rw [finSumN_congr n _ (fun j1 => if j1 = i1 then n * n else 0) (fun j1 => by
      by_cases h : j1 = i1
      · subst h; simp
      · simp [h, Ne.symm h])]
    exact finSumN_eq_val i1 (n * n)
  simp only [hstep5, finSumN_const]
  grind

private theorem count_twoCycleXY (n : Nat) :
    sumOverMonomials n (fun m =>
      if m.i1 ≠ m.j1 ∧ m.i2 = m.j1 ∧ m.j2 = m.i1 ∧ m.i3 = m.j3 then 1 else 0) =
      n ^ 2 * (n - 1) := by
  unfold sumOverMonomials
  have h1 : ∀ i1 j1 i2 j2 i3 : Fin n,
      finSumN n (fun j3 => if i1 ≠ j1 ∧ i2 = j1 ∧ j2 = i1 ∧ i3 = j3 then 1 else 0) =
        if i1 ≠ j1 ∧ i2 = j1 ∧ j2 = i1 then 1 else 0 := by
    intro i1 j1 i2 j2 i3
    by_cases hc : i1 ≠ j1 ∧ i2 = j1 ∧ j2 = i1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun j3 => if j3 = i3 then 1 else 0) (fun j3 => by
        by_cases h : j3 = i3
        · subst h; simp [hc]
        · simp [hc, h, Ne.symm h])]
      exact finSumN_eq_val i3 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun j3 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.1⟩)
  simp only [h1]
  have h2 : ∀ i1 j1 i2 j2 : Fin n,
      finSumN n (fun _ : Fin n => if i1 ≠ j1 ∧ i2 = j1 ∧ j2 = i1 then 1 else 0) =
        if i1 ≠ j1 ∧ i2 = j1 ∧ j2 = i1 then n else 0 := by
    intro i1 j1 i2 j2; rw [finSumN_const]; split <;> simp
  simp only [h2]
  have h3 : ∀ i1 j1 i2 : Fin n,
      finSumN n (fun j2 => if i1 ≠ j1 ∧ i2 = j1 ∧ j2 = i1 then n else 0) =
        if i1 ≠ j1 ∧ i2 = j1 then n else 0 := by
    intro i1 j1 i2
    by_cases hc : i1 ≠ j1 ∧ i2 = j1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun j2 => if j2 = i1 then n else 0)
        (fun j2 => by by_cases h : j2 = i1 <;> simp [hc, h])]
      exact finSumN_eq_val i1 n
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun j2 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1⟩)
  simp only [h3]
  have h4 : ∀ i1 j1 : Fin n,
      finSumN n (fun i2 => if i1 ≠ j1 ∧ i2 = j1 then n else 0) =
        if i1 ≠ j1 then n else 0 := by
    intro i1 j1
    by_cases hc : i1 ≠ j1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun i2 => if i2 = j1 then n else 0)
        (fun i2 => by by_cases h : i2 = j1 <;> simp [hc, h])]
      exact finSumN_eq_val j1 n
    · rw [ite_eq_right hc]; exact finSumN_eq_zero n _ (fun i2 => by simp [hc])
  simp only [h4]
  have h5 : ∀ i1 : Fin n,
      finSumN n (fun j1 => if i1 ≠ j1 then n else 0) = (n - 1) * n := by
    intro i1
    rw [finSumN_congr n _ (fun j1 => if j1 ≠ i1 then n else 0) (fun j1 => by
      by_cases h : j1 = i1
      · subst h; simp
      · simp [h, Ne.symm h])]
    exact finSumN_ne_val i1 n
  simp only [h5, finSumN_const]
  grind

private theorem count_twoCycleXZ (n : Nat) :
    sumOverMonomials n (fun m =>
      if m.i1 ≠ m.j1 ∧ m.i3 = m.j1 ∧ m.j3 = m.i1 ∧ m.i2 = m.j2 then 1 else 0) =
      n ^ 2 * (n - 1) := by
  unfold sumOverMonomials
  have h1 : ∀ i1 j1 i2 j2 i3 : Fin n,
      finSumN n (fun j3 => if i1 ≠ j1 ∧ i3 = j1 ∧ j3 = i1 ∧ i2 = j2 then 1 else 0) =
        if i1 ≠ j1 ∧ i3 = j1 ∧ i2 = j2 then 1 else 0 := by
    intro i1 j1 i2 j2 i3
    by_cases hc : i1 ≠ j1 ∧ i3 = j1 ∧ i2 = j2
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun j3 => if j3 = i1 then 1 else 0)
        (fun j3 => by by_cases h : j3 = i1 <;> simp [hc, h])]
      exact finSumN_eq_val i1 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun j3 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.2⟩)
  simp only [h1]
  have h2 : ∀ i1 j1 i2 j2 : Fin n,
      finSumN n (fun i3 => if i1 ≠ j1 ∧ i3 = j1 ∧ i2 = j2 then 1 else 0) =
        if i1 ≠ j1 ∧ i2 = j2 then 1 else 0 := by
    intro i1 j1 i2 j2
    by_cases hc : i1 ≠ j1 ∧ i2 = j2
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun i3 => if i3 = j1 then 1 else 0)
        (fun i3 => by by_cases h : i3 = j1 <;> simp [hc, h])]
      exact finSumN_eq_val j1 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun i3 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.2⟩)
  simp only [h2]
  have h3 : ∀ i1 j1 i2 : Fin n,
      finSumN n (fun j2 => if i1 ≠ j1 ∧ i2 = j2 then 1 else 0) =
        if i1 ≠ j1 then 1 else 0 := by
    intro i1 j1 i2
    by_cases hc : i1 ≠ j1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun j2 => if j2 = i2 then 1 else 0) (fun j2 => by
        by_cases h : j2 = i2
        · subst h; simp [hc]
        · simp [hc, h, Ne.symm h])]
      exact finSumN_eq_val i2 1
    · rw [ite_eq_right hc]; exact finSumN_eq_zero n _ (fun j2 => by simp [hc])
  simp only [h3]
  have h4 : ∀ i1 j1 : Fin n,
      finSumN n (fun _ : Fin n => if i1 ≠ j1 then 1 else 0) =
        if i1 ≠ j1 then n else 0 := by
    intro i1 j1; rw [finSumN_const]; split <;> simp
  simp only [h4]
  have h5 : ∀ i1 : Fin n,
      finSumN n (fun j1 => if i1 ≠ j1 then n else 0) = (n - 1) * n := by
    intro i1
    rw [finSumN_congr n _ (fun j1 => if j1 ≠ i1 then n else 0) (fun j1 => by
      by_cases h : j1 = i1
      · subst h; simp
      · simp [h, Ne.symm h])]
    exact finSumN_ne_val i1 n
  simp only [h5, finSumN_const]
  grind

private theorem count_twoCycleYZ (n : Nat) :
    sumOverMonomials n (fun m =>
      if m.i2 ≠ m.j2 ∧ m.i3 = m.j2 ∧ m.j3 = m.i2 ∧ m.i1 = m.j1 then 1 else 0) =
      n ^ 2 * (n - 1) := by
  unfold sumOverMonomials
  have h1 : ∀ i1 j1 i2 j2 i3 : Fin n,
      finSumN n (fun j3 => if i2 ≠ j2 ∧ i3 = j2 ∧ j3 = i2 ∧ i1 = j1 then 1 else 0) =
        if i2 ≠ j2 ∧ i3 = j2 ∧ i1 = j1 then 1 else 0 := by
    intro i1 j1 i2 j2 i3
    by_cases hc : i2 ≠ j2 ∧ i3 = j2 ∧ i1 = j1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun j3 => if j3 = i2 then 1 else 0)
        (fun j3 => by by_cases h : j3 = i2 <;> simp [hc, h])]
      exact finSumN_eq_val i2 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun j3 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.2⟩)
  simp only [h1]
  have h2 : ∀ i1 j1 i2 j2 : Fin n,
      finSumN n (fun i3 => if i2 ≠ j2 ∧ i3 = j2 ∧ i1 = j1 then 1 else 0) =
        if i2 ≠ j2 ∧ i1 = j1 then 1 else 0 := by
    intro i1 j1 i2 j2
    by_cases hc : i2 ≠ j2 ∧ i1 = j1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun i3 => if i3 = j2 then 1 else 0)
        (fun i3 => by by_cases h : i3 = j2 <;> simp [hc, h])]
      exact finSumN_eq_val j2 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun i3 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.2⟩)
  simp only [h2]
  have h3 : ∀ i1 j1 i2 : Fin n,
      finSumN n (fun j2 => if i2 ≠ j2 ∧ i1 = j1 then 1 else 0) =
        if i1 = j1 then n - 1 else 0 := by
    intro i1 j1 i2
    by_cases h11 : i1 = j1
    · rw [ite_eq_left h11]
      rw [finSumN_congr n _ (fun j2 => if j2 ≠ i2 then 1 else 0) (fun j2 => by
        by_cases h : j2 = i2
        · subst h; simp [h11]
        · simp [h11, h, Ne.symm h])]
      simpa using finSumN_ne_val i2 1
    · rw [ite_eq_right h11]; exact finSumN_eq_zero n _ (fun j2 => by simp [h11])
  simp only [h3]
  have h4 : ∀ i1 j1 : Fin n,
      finSumN n (fun _ : Fin n => if i1 = j1 then n - 1 else 0) =
        if i1 = j1 then n * (n - 1) else 0 := by
    intro i1 j1; rw [finSumN_const]; split <;> simp
  simp only [h4]
  have h5 : ∀ i1 : Fin n,
      finSumN n (fun j1 => if i1 = j1 then n * (n - 1) else 0) = n * (n - 1) := by
    intro i1
    rw [finSumN_congr n _ (fun j1 => if j1 = i1 then n * (n - 1) else 0) (fun j1 => by
      by_cases h : j1 = i1
      · subst h; simp
      · simp [h, Ne.symm h])]
    exact finSumN_eq_val i1 (n * (n - 1))
  simp only [h5, finSumN_const]
  grind

private theorem count_trianglePlus (n : Nat) :
    sumOverMonomials n (fun m =>
      if m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j2 ∧ m.j2 ≠ m.i1 ∧ m.i2 = m.j1 ∧ m.i3 = m.j2 ∧ m.j3 = m.i1
      then 1 else 0) = n * (n - 1) * (n - 2) := by
  unfold sumOverMonomials
  have h1 : ∀ i1 j1 i2 j2 i3 : Fin n,
      finSumN n (fun j3 =>
        if i1 ≠ j1 ∧ j1 ≠ j2 ∧ j2 ≠ i1 ∧ i2 = j1 ∧ i3 = j2 ∧ j3 = i1 then 1 else 0) =
      if i1 ≠ j1 ∧ j1 ≠ j2 ∧ j2 ≠ i1 ∧ i2 = j1 ∧ i3 = j2 then 1 else 0 := by
    intro i1 j1 i2 j2 i3
    by_cases hc : i1 ≠ j1 ∧ j1 ≠ j2 ∧ j2 ≠ i1 ∧ i2 = j1 ∧ i3 = j2
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun j3 => if j3 = i1 then 1 else 0)
        (fun j3 => by by_cases h : j3 = i1 <;> simp [hc, h])]
      exact finSumN_eq_val i1 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun j3 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
  simp only [h1]
  have h2 : ∀ i1 j1 i2 j2 : Fin n,
      finSumN n (fun i3 =>
        if i1 ≠ j1 ∧ j1 ≠ j2 ∧ j2 ≠ i1 ∧ i2 = j1 ∧ i3 = j2 then 1 else 0) =
      if i1 ≠ j1 ∧ j1 ≠ j2 ∧ j2 ≠ i1 ∧ i2 = j1 then 1 else 0 := by
    intro i1 j1 i2 j2
    by_cases hc : i1 ≠ j1 ∧ j1 ≠ j2 ∧ j2 ≠ i1 ∧ i2 = j1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun i3 => if i3 = j2 then 1 else 0)
        (fun i3 => by by_cases h : i3 = j2 <;> simp [hc, h])]
      exact finSumN_eq_val j2 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun i3 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  simp only [h2]
  have h3 : ∀ i1 j1 i2 : Fin n,
      finSumN n (fun j2 =>
        if i1 ≠ j1 ∧ j1 ≠ j2 ∧ j2 ≠ i1 ∧ i2 = j1 then 1 else 0) =
      if i1 ≠ j1 ∧ i2 = j1 then n - 2 else 0 := by
    intro i1 j1 i2
    by_cases hc : i1 ≠ j1 ∧ i2 = j1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun j2 => if j2 ≠ i1 ∧ j2 ≠ j1 then 1 else 0)
        (fun j2 => by
          by_cases ha : j2 = i1
          · simp [hc, ha]
          · by_cases hb : j2 = j1
            · simp [hc, hb]
            · simp [hc, ha, hb, Ne.symm hb])]
      simpa using finSumN_ne2_val i1 j1 hc.1 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun j2 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.2.2⟩)
  simp only [h3]
  have h4 : ∀ i1 j1 : Fin n,
      finSumN n (fun i2 => if i1 ≠ j1 ∧ i2 = j1 then n - 2 else 0) =
        if i1 ≠ j1 then n - 2 else 0 := by
    intro i1 j1
    by_cases hc : i1 ≠ j1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun i2 => if i2 = j1 then n - 2 else 0)
        (fun i2 => by by_cases h : i2 = j1 <;> simp [hc, h])]
      exact finSumN_eq_val j1 (n - 2)
    · rw [ite_eq_right hc]; exact finSumN_eq_zero n _ (fun i2 => by simp [hc])
  simp only [h4]
  have h5 : ∀ i1 : Fin n,
      finSumN n (fun j1 => if i1 ≠ j1 then n - 2 else 0) = (n - 1) * (n - 2) := by
    intro i1
    rw [finSumN_congr n _ (fun j1 => if j1 ≠ i1 then n - 2 else 0) (fun j1 => by
      by_cases h : j1 = i1
      · subst h; simp
      · simp [h, Ne.symm h])]
    exact finSumN_ne_val i1 (n - 2)
  simp only [h5, finSumN_const]
  grind

private theorem count_triangleMinus (n : Nat) :
    sumOverMonomials n (fun m =>
      if m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j3 ∧ m.j3 ≠ m.i1 ∧ m.i3 = m.j1 ∧ m.i2 = m.j3 ∧ m.j2 = m.i1
      then 1 else 0) = n * (n - 1) * (n - 2) := by
  unfold sumOverMonomials
  have h1 : ∀ i1 j1 i2 j2 i3 : Fin n,
      finSumN n (fun j3 =>
        if i1 ≠ j1 ∧ j1 ≠ j3 ∧ j3 ≠ i1 ∧ i3 = j1 ∧ i2 = j3 ∧ j2 = i1 then 1 else 0) =
      if i1 ≠ j1 ∧ j1 ≠ i2 ∧ i2 ≠ i1 ∧ i3 = j1 ∧ j2 = i1 then 1 else 0 := by
    intro i1 j1 i2 j2 i3
    by_cases hc : i1 ≠ j1 ∧ j1 ≠ i2 ∧ i2 ≠ i1 ∧ i3 = j1 ∧ j2 = i1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun j3 => if j3 = i2 then 1 else 0)
        (fun j3 => by
          by_cases h : j3 = i2
          · subst h; simp [hc]
          · simp [h, Ne.symm h])]
      exact finSumN_eq_val i2 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun j3 => by
        rw [ite_eq_right]; intro h
        have hi2 : i2 = j3 := h.2.2.2.2.1
        rw [← hi2] at h
        exact hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩)
  simp only [h1]
  have h2 : ∀ i1 j1 i2 j2 : Fin n,
      finSumN n (fun i3 =>
        if i1 ≠ j1 ∧ j1 ≠ i2 ∧ i2 ≠ i1 ∧ i3 = j1 ∧ j2 = i1 then 1 else 0) =
      if i1 ≠ j1 ∧ j1 ≠ i2 ∧ i2 ≠ i1 ∧ j2 = i1 then 1 else 0 := by
    intro i1 j1 i2 j2
    by_cases hc : i1 ≠ j1 ∧ j1 ≠ i2 ∧ i2 ≠ i1 ∧ j2 = i1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun i3 => if i3 = j1 then 1 else 0)
        (fun i3 => by by_cases h : i3 = j1 <;> simp [hc, h])]
      exact finSumN_eq_val j1 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun i3 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
  simp only [h2]
  have h3 : ∀ i1 j1 i2 : Fin n,
      finSumN n (fun j2 =>
        if i1 ≠ j1 ∧ j1 ≠ i2 ∧ i2 ≠ i1 ∧ j2 = i1 then 1 else 0) =
      if i1 ≠ j1 ∧ j1 ≠ i2 ∧ i2 ≠ i1 then 1 else 0 := by
    intro i1 j1 i2
    by_cases hc : i1 ≠ j1 ∧ j1 ≠ i2 ∧ i2 ≠ i1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun j2 => if j2 = i1 then 1 else 0)
        (fun j2 => by by_cases h : j2 = i1 <;> simp [hc, h])]
      exact finSumN_eq_val i1 1
    · rw [ite_eq_right hc]
      exact finSumN_eq_zero n _ (fun j2 => by
        rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.1⟩)
  simp only [h3]
  have h4 : ∀ i1 j1 : Fin n,
      finSumN n (fun i2 => if i1 ≠ j1 ∧ j1 ≠ i2 ∧ i2 ≠ i1 then 1 else 0) =
        if i1 ≠ j1 then n - 2 else 0 := by
    intro i1 j1
    by_cases hc : i1 ≠ j1
    · rw [ite_eq_left hc]
      rw [finSumN_congr n _ (fun i2 => if i2 ≠ i1 ∧ i2 ≠ j1 then 1 else 0)
        (fun i2 => by
          by_cases ha : i2 = i1
          · simp [hc, ha]
          · by_cases hb : i2 = j1
            · simp [hc, hb]
            · simp [hc, ha, hb, Ne.symm hb])]
      simpa using finSumN_ne2_val i1 j1 hc 1
    · rw [ite_eq_right hc]; exact finSumN_eq_zero n _ (fun i2 => by simp [hc])
  simp only [h4]
  have h5 : ∀ i1 : Fin n,
      finSumN n (fun j1 => if i1 ≠ j1 then n - 2 else 0) = (n - 1) * (n - 2) := by
    intro i1
    rw [finSumN_congr n _ (fun j1 => if j1 ≠ i1 then n - 2 else 0) (fun j1 => by
      by_cases h : j1 = i1
      · subst h; simp
      · simp [h, Ne.symm h])]
    exact finSumN_ne_val i1 (n - 2)
  simp only [h5, finSumN_const]
  grind

/-- B1 (exact count on full arrays, general `n`):
    the number of clock-invariant trilinear monomials on `(Fin n)^6` equals
    `n^3 + 3 n^2 (n - 1) + 2 n (n - 1) (n - 2)` for every `n : Nat`. -/
theorem countBalanced_formula (n : Nat) :
    countBalanced n = n ^ 3 + 3 * n ^ 2 * (n - 1) + 2 * n * (n - 1) * (n - 2) := by
  unfold countBalanced
  have hpart : ∀ m : Monomial3 n,
      (if isBalancedBool m then 1 else 0) =
        (if m.i1 = m.j1 ∧ m.i2 = m.j2 ∧ m.i3 = m.j3 then 1 else 0) +
        (if m.i1 ≠ m.j1 ∧ m.i2 = m.j1 ∧ m.j2 = m.i1 ∧ m.i3 = m.j3 then 1 else 0) +
        (if m.i1 ≠ m.j1 ∧ m.i3 = m.j1 ∧ m.j3 = m.i1 ∧ m.i2 = m.j2 then 1 else 0) +
        (if m.i2 ≠ m.j2 ∧ m.i3 = m.j2 ∧ m.j3 = m.i2 ∧ m.i1 = m.j1 then 1 else 0) +
        (if m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j2 ∧ m.j2 ≠ m.i1 ∧ m.i2 = m.j1 ∧ m.i3 = m.j2 ∧ m.j3 = m.i1 then 1 else 0) +
        (if m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j3 ∧ m.j3 ≠ m.i1 ∧ m.i3 = m.j1 ∧ m.i2 = m.j3 ∧ m.j2 = m.i1 then 1 else 0) := by
    intro m
    by_cases hb : isBalancedBool m = true
    · rw [ite_eq_left hb]
      have hbal : IsBalanced m := (isBalancedBool_eq_true_iff m).mp hb
      rcases (balanced_iff_classes m).mp hbal with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, h4, Ne.symm h1]; intro a _ _; exact a
      · simp [h1, h2, h3, h4, Ne.symm h1]; intro a _ _; exact a
      · simp [h1, h2, h3, h4, Ne.symm h1]
      · simp [h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2]
      · simp [h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2]
    · have hb' : isBalancedBool m = false := by cases h : isBalancedBool m <;> simp_all
      rw [hb']
      have hnbal : ¬ IsBalanced m := fun h => hb ((isBalancedBool_eq_true_iff m).mpr h)
      have hnclass := fun hc => hnbal ((balanced_iff_classes m).mpr hc)
      have c1 : ¬ (m.i1 = m.j1 ∧ m.i2 = m.j2 ∧ m.i3 = m.j3) := fun h => hnclass (Or.inl h)
      have c2 : ¬ (m.i1 ≠ m.j1 ∧ m.i2 = m.j1 ∧ m.j2 = m.i1 ∧ m.i3 = m.j3) := fun h => hnclass (Or.inr (Or.inl h))
      have c3 : ¬ (m.i1 ≠ m.j1 ∧ m.i3 = m.j1 ∧ m.j3 = m.i1 ∧ m.i2 = m.j2) := fun h => hnclass (Or.inr (Or.inr (Or.inl h)))
      have c4 : ¬ (m.i2 ≠ m.j2 ∧ m.i3 = m.j2 ∧ m.j3 = m.i2 ∧ m.i1 = m.j1) := fun h => hnclass (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have c5 : ¬ (m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j2 ∧ m.j2 ≠ m.i1 ∧ m.i2 = m.j1 ∧ m.i3 = m.j2 ∧ m.j3 = m.i1) :=
        fun h => hnclass (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      have c6 : ¬ (m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j3 ∧ m.j3 ≠ m.i1 ∧ m.i3 = m.j1 ∧ m.i2 = m.j3 ∧ m.j2 = m.i1) :=
        fun h => hnclass (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      simp [c1, c2, c3, c4, c5, c6]
  rw [sumOverMonomials_congr n _ _ hpart]
  rw [sumOverMonomials_add, sumOverMonomials_add, sumOverMonomials_add, sumOverMonomials_add, sumOverMonomials_add]
  rw [count_threeLoops, count_twoCycleXY, count_twoCycleXZ, count_twoCycleYZ,
      count_trianglePlus, count_triangleMinus]
  grind

/-- B1 (off-diagonal count, general `n`): on off-diagonal arrays, there are exactly `2 n (n - 1) (n - 2)`
    balanced monomials. -/
theorem countOffDiagBalanced_formula (n : Nat) :
    countOffDiagBalanced n = 2 * n * (n - 1) * (n - 2) := by
  unfold countOffDiagBalanced
  have hpart : ∀ m : Monomial3 n,
      (if isBalancedBool m && decide (m.i1 ≠ m.j1 ∧ m.i2 ≠ m.j2 ∧ m.i3 ≠ m.j3) then 1 else 0) =
        (if m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j2 ∧ m.j2 ≠ m.i1 ∧ m.i2 = m.j1 ∧ m.i3 = m.j2 ∧ m.j3 = m.i1 then 1 else 0) +
        (if m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j3 ∧ m.j3 ≠ m.i1 ∧ m.i3 = m.j1 ∧ m.i2 = m.j3 ∧ m.j2 = m.i1 then 1 else 0) := by
    intro m
    by_cases hoff : m.i1 ≠ m.j1 ∧ m.i2 ≠ m.j2 ∧ m.i3 ≠ m.j3
    · by_cases hb : isBalancedBool m = true
      · have hbal : IsBalanced m := (isBalancedBool_eq_true_iff m).mp hb
        rw [hb, decide_eq_true hoff]
        rcases (offDiag_balanced_iff_triangles m hoff).mp hbal with hp | hm
        · rcases hp with ⟨a1, a2, a3, a4, a5, a6⟩
          simp [a1, a2, a3, a4, a5, a6]
        · rcases hm with ⟨a1, a2, a3, a4, a5, a6⟩
          simp [a1, a2, a3, a4, a5, a6]
      · have hb' : isBalancedBool m = false := by cases h : isBalancedBool m <;> simp_all
        have hnbal : ¬ IsBalanced m := fun h => hb ((isBalancedBool_eq_true_iff m).mpr h)
        have hntri := fun h => hnbal ((offDiag_balanced_iff_triangles m hoff).mpr h)
        have c1 : ¬ IsTrianglePlus m := fun h => hntri (Or.inl h)
        have c2 : ¬ IsTriangleMinus m := fun h => hntri (Or.inr h)
        unfold IsTrianglePlus at c1
        unfold IsTriangleMinus at c2
        simp [hb', c1, c2]
    · have c1 : ¬ (m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j2 ∧ m.j2 ≠ m.i1 ∧ m.i2 = m.j1 ∧ m.i3 = m.j2 ∧ m.j3 = m.i1) := by
        rintro ⟨a1, a2, a3, a4, a5, a6⟩
        exact hoff ⟨a1, by rw [a4]; exact a2, by rw [a5, a6]; exact a3⟩
      have c2 : ¬ (m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j3 ∧ m.j3 ≠ m.i1 ∧ m.i3 = m.j1 ∧ m.i2 = m.j3 ∧ m.j2 = m.i1) := by
        rintro ⟨a1, a2, a3, a4, a5, a6⟩
        exact hoff ⟨a1, by rw [a5, a6]; exact a3, by rw [a4]; exact a2⟩
      simp [hoff, c1, c2]
  rw [sumOverMonomials_congr n _ _ hpart, sumOverMonomials_add, count_trianglePlus, count_triangleMinus]
  grind

/-- The 16 `S_n`-orbits of clock-invariant trilinear monomials (`5 + 9 + 2 = 16`). -/
inductive Orbit16 where
  -- 5 three-loop orbits (Bell number B_3 = 1 + 3 + 1)
  | loopAllEq       -- x_i y_i z_i
  | loopXY          -- x_i y_i z_j (i ≠ j)
  | loopXZ          -- x_i y_j z_i (i ≠ j)
  | loopYZ          -- x_j y_i z_i (i ≠ j)
  | loopAllNe       -- x_i y_j z_k (pairwise distinct)
  -- 9 two-cycle + loop orbits (3 loop legs × 3 positions k=i, k=j, k∉{i,j})
  | cycXY_kEqI      -- X_{ij} Y_{ji} z_i (i ≠ j)
  | cycXY_kEqJ      -- X_{ij} Y_{ji} z_j (i ≠ j)
  | cycXY_kNe       -- X_{ij} Y_{ji} z_k (i,j,k distinct)
  | cycXZ_kEqI      -- X_{ij} y_i Z_{ji} (i ≠ j)
  | cycXZ_kEqJ      -- X_{ij} y_j Z_{ji} (i ≠ j)
  | cycXZ_kNe       -- X_{ij} y_k Z_{ji} (i,j,k distinct)
  | cycYZ_kEqI      -- x_i Y_{ij} Z_{ji} (i ≠ j)
  | cycYZ_kEqJ      -- x_j Y_{ij} Z_{ji} (i ≠ j)
  | cycYZ_kNe       -- x_k Y_{ij} Z_{ji} (i,j,k distinct)
  -- 2 distinct-triangle orbits
  | triPlus         -- X_{ij} Y_{jk} Z_{ki} (i,j,k distinct)
  | triMinus        -- X_{ij} Z_{jk} Y_{ki} (i,j,k distinct)
  deriving DecidableEq, Repr

/-- Complete list of all 16 orbit labels (`5 + 9 + 2 = 16`). -/
def Orbit16.all : List Orbit16 :=
  [ .loopAllEq, .loopXY, .loopXZ, .loopYZ, .loopAllNe,
    .cycXY_kEqI, .cycXY_kEqJ, .cycXY_kNe,
    .cycXZ_kEqI, .cycXZ_kEqJ, .cycXZ_kNe,
    .cycYZ_kEqI, .cycYZ_kEqJ, .cycYZ_kNe,
    .triPlus, .triMinus ]

/-- Simultaneous vertex relabelling `S_n` acting on a trilinear monomial. -/
def actPerm {n : Nat} (σ : Perm n) (m : Monomial3 n) : Monomial3 n :=
  ⟨σ.toFun m.i1, σ.toFun m.j1, σ.toFun m.i2, σ.toFun m.j2, σ.toFun m.i3, σ.toFun m.j3⟩

/-- Classify a monomial into its unique `Orbit16` if balanced, or `none` if unbalanced. -/
def classifyOrbit {n : Nat} (m : Monomial3 n) : Option Orbit16 :=
  if m.i1 = m.j1 ∧ m.i2 = m.j2 ∧ m.i3 = m.j3 then
    if m.i1 = m.i2 then
      if m.i2 = m.i3 then some .loopAllEq else some .loopXY
    else if m.i1 = m.i3 then some .loopXZ
    else if m.i2 = m.i3 then some .loopYZ
    else some .loopAllNe
  else if m.i1 ≠ m.j1 ∧ m.i2 = m.j1 ∧ m.j2 = m.i1 ∧ m.i3 = m.j3 then
    if m.i3 = m.i1 then some .cycXY_kEqI
    else if m.i3 = m.j1 then some .cycXY_kEqJ
    else some .cycXY_kNe
  else if m.i1 ≠ m.j1 ∧ m.i3 = m.j1 ∧ m.j3 = m.i1 ∧ m.i2 = m.j2 then
    if m.i2 = m.i1 then some .cycXZ_kEqI
    else if m.i2 = m.j1 then some .cycXZ_kEqJ
    else some .cycXZ_kNe
  else if m.i2 ≠ m.j2 ∧ m.i3 = m.j2 ∧ m.j3 = m.i2 ∧ m.i1 = m.j1 then
    if m.i1 = m.i2 then some .cycYZ_kEqI
    else if m.i1 = m.j2 then some .cycYZ_kEqJ
    else some .cycYZ_kNe
  else if m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j2 ∧ m.j2 ≠ m.i1 ∧ m.i2 = m.j1 ∧ m.i3 = m.j2 ∧ m.j3 = m.i1 then
    some .triPlus
  else if m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j3 ∧ m.j3 ≠ m.i1 ∧ m.i3 = m.j1 ∧ m.i2 = m.j3 ∧ m.j2 = m.i1 then
    some .triMinus
  else none

/-- `classifyOrbit m` returns `some _` iff `m` is balanced. -/
theorem classifyOrbit_isSome_iff_balanced {n : Nat} (m : Monomial3 n) :
    (classifyOrbit m).isSome = true ↔ IsBalanced m := by
  rw [balanced_iff_classes]
  unfold classifyOrbit IsThreeLoops IsTwoCycleXY IsTwoCycleXZ IsTwoCycleYZ IsTrianglePlus IsTriangleMinus
  by_cases c1 : m.i1 = m.j1 ∧ m.i2 = m.j2 ∧ m.i3 = m.j3
  · rw [ite_eq_left c1]; split <;> (try split) <;> (try split) <;> simp [c1]
  · rw [ite_eq_right c1]
    by_cases c2 : m.i1 ≠ m.j1 ∧ m.i2 = m.j1 ∧ m.j2 = m.i1 ∧ m.i3 = m.j3
    · rw [ite_eq_left c2]; split <;> (try split) <;> simp [c2]
    · rw [ite_eq_right c2]
      by_cases c3 : m.i1 ≠ m.j1 ∧ m.i3 = m.j1 ∧ m.j3 = m.i1 ∧ m.i2 = m.j2
      · rw [ite_eq_left c3]; split <;> (try split) <;> simp [c3]
      · rw [ite_eq_right c3]
        by_cases c4 : m.i2 ≠ m.j2 ∧ m.i3 = m.j2 ∧ m.j3 = m.i2 ∧ m.i1 = m.j1
        · rw [ite_eq_left c4]; split <;> (try split) <;> simp [c4]
        · rw [ite_eq_right c4]
          by_cases c5 : m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j2 ∧ m.j2 ≠ m.i1 ∧ m.i2 = m.j1 ∧ m.i3 = m.j2 ∧ m.j3 = m.i1
          · rw [ite_eq_left c5]; simp [c5]
          · rw [ite_eq_right c5]
            by_cases c6 : m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j3 ∧ m.j3 ≠ m.i1 ∧ m.i3 = m.j1 ∧ m.i2 = m.j3 ∧ m.j2 = m.i1
            · rw [ite_eq_left c6]; simp [c6]
            · rw [ite_eq_right c6]; simp [c1, c2, c3, c4, c5, c6]

/-- `classifyOrbit` is invariant under every simultaneous relabelling `σ : Perm n`. -/
theorem classifyOrbit_perm_invariant {n : Nat} (σ : Perm n) (m : Monomial3 n) :
    classifyOrbit (actPerm σ m) = classifyOrbit m := by
  have heq : ∀ x y : Fin n, (σ.toFun x = σ.toFun y) ↔ (x = y) :=
    fun x y => ⟨fun h => σ.injective h, fun h => h ▸ rfl⟩
  have hne : ∀ x y : Fin n, (σ.toFun x ≠ σ.toFun y) ↔ (x ≠ y) :=
    fun x y => ⟨fun h hxy => h (hxy ▸ rfl), fun h hxy => h (σ.injective hxy)⟩
  unfold classifyOrbit actPerm
  simp only [heq, hne]

/-- Canonical representative of each of the 16 orbits for any `n ≥ 3`. -/
def orbitRep {n : Nat} (hn : 3 ≤ n) (o : Orbit16) : Monomial3 n :=
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  match o with
  | .loopAllEq  => ⟨v0, v0, v0, v0, v0, v0⟩
  | .loopXY     => ⟨v0, v0, v0, v0, v1, v1⟩
  | .loopXZ     => ⟨v0, v0, v1, v1, v0, v0⟩
  | .loopYZ     => ⟨v1, v1, v0, v0, v0, v0⟩
  | .loopAllNe  => ⟨v0, v0, v1, v1, v2, v2⟩
  | .cycXY_kEqI => ⟨v0, v1, v1, v0, v0, v0⟩
  | .cycXY_kEqJ => ⟨v0, v1, v1, v0, v1, v1⟩
  | .cycXY_kNe  => ⟨v0, v1, v1, v0, v2, v2⟩
  | .cycXZ_kEqI => ⟨v0, v1, v0, v0, v1, v0⟩
  | .cycXZ_kEqJ => ⟨v0, v1, v1, v1, v1, v0⟩
  | .cycXZ_kNe  => ⟨v0, v1, v2, v2, v1, v0⟩
  | .cycYZ_kEqI => ⟨v0, v0, v0, v1, v1, v0⟩
  | .cycYZ_kEqJ => ⟨v1, v1, v0, v1, v1, v0⟩
  | .cycYZ_kNe  => ⟨v2, v2, v0, v1, v1, v0⟩
  | .triPlus    => ⟨v0, v1, v1, v2, v2, v0⟩
  | .triMinus   => ⟨v0, v1, v2, v0, v1, v2⟩

/-- B2 (surjectivity for `n ≥ 3`): every one of the 16 orbits is nonempty for `n ≥ 3`. -/
theorem orbitRep_classify {n : Nat} (hn : 3 ≤ n) (o : Orbit16) :
    classifyOrbit (orbitRep hn o) = some o := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  cases o <;>
    simp [orbitRep, classifyOrbit, h01, h12, h02, h01.symm, h12.symm, h02.symm]

/-- Helper: every monomial with `classifyOrbit m = some o` is `S_n`-equivalent to `orbitRep hn o`. -/
private theorem exists_perm_to_orbitRep {n : Nat} (hn : 3 ≤ n) (m : Monomial3 n) (o : Orbit16)
    (h : classifyOrbit m = some o) :
    ∃ σ : Perm n, actPerm σ m = orbitRep hn o := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by intro h; have hv := congrArg Fin.val h; simp [v0, v1] at hv
  have h12 : v1 ≠ v2 := by intro h; have hv := congrArg Fin.val h; simp [v1, v2] at hv
  have h20 : v2 ≠ v0 := by intro h; have hv := congrArg Fin.val h; simp [v2, v0] at hv
  unfold classifyOrbit at h
  by_cases c1 : m.i1 = m.j1 ∧ m.i2 = m.j2 ∧ m.i3 = m.j3
  · rw [ite_eq_left c1] at h
    rcases c1 with ⟨e1, e2, e3⟩
    by_cases d12 : m.i1 = m.i2
    · rw [ite_eq_left d12] at h
      by_cases d23 : m.i2 = m.i3
      · rw [ite_eq_left d23] at h; cases h
        obtain ⟨σ, hσ⟩ := Perm.exists_map1 m.i1 v0
        refine ⟨σ, ?_⟩; cases m; simp only at e1 e2 e3 d12 d23 hσ
        subst e1; subst d12; subst e2; subst d23; subst e3
        simp [actPerm, orbitRep, hσ, v0]
      · rw [ite_eq_right d23] at h; cases h
        obtain ⟨σ, hσ0, hσ1⟩ := Perm.exists_map2 m.i1 m.i3 v0 v1 (by rw [d12]; exact d23) h01
        refine ⟨σ, ?_⟩; cases m; simp only at e1 e2 e3 d12 hσ0 hσ1
        subst e1; subst d12; subst e2; subst e3
        simp [actPerm, orbitRep, hσ0, hσ1, v0, v1]
    · rw [ite_eq_right d12] at h
      by_cases d13 : m.i1 = m.i3
      · rw [ite_eq_left d13] at h; cases h
        obtain ⟨σ, hσ0, hσ1⟩ := Perm.exists_map2 m.i1 m.i2 v0 v1 d12 h01
        refine ⟨σ, ?_⟩; cases m; simp only at e1 e2 e3 d13 hσ0 hσ1
        subst e1; subst e2; subst d13; subst e3
        simp [actPerm, orbitRep, hσ0, hσ1, v0, v1]
      · rw [ite_eq_right d13] at h
        by_cases d23 : m.i2 = m.i3
        · rw [ite_eq_left d23] at h; cases h
          obtain ⟨σ, hσ0, hσ1⟩ := Perm.exists_map2 m.i2 m.i1 v0 v1 (Ne.symm d12) h01
          refine ⟨σ, ?_⟩; cases m; simp only at e1 e2 e3 d23 hσ0 hσ1
          subst e1; subst e2; subst d23; subst e3
          simp [actPerm, orbitRep, hσ0, hσ1, v0, v1]
        · rw [ite_eq_right d23] at h; cases h
          obtain ⟨σ, hσ0, hσ1, hσ2⟩ := Perm.exists_map3 m.i1 m.i2 m.i3 v0 v1 v2 d12 d23 (Ne.symm d13) h01 h12 h20
          refine ⟨σ, ?_⟩; cases m; simp only at e1 e2 e3 hσ0 hσ1 hσ2
          subst e1; subst e2; subst e3
          simp [actPerm, orbitRep, hσ0, hσ1, hσ2, v0, v1, v2]
  · rw [ite_eq_right c1] at h
    by_cases c2 : m.i1 ≠ m.j1 ∧ m.i2 = m.j1 ∧ m.j2 = m.i1 ∧ m.i3 = m.j3
    · rw [ite_eq_left c2] at h
      rcases c2 with ⟨ne1, e2, e3, e4⟩
      by_cases dk1 : m.i3 = m.i1
      · rw [ite_eq_left dk1] at h; cases h
        obtain ⟨σ, hσ0, hσ1⟩ := Perm.exists_map2 m.i1 m.j1 v0 v1 ne1 h01
        refine ⟨σ, ?_⟩; cases m; simp only at e2 e3 e4 dk1 hσ0 hσ1
        subst e2; subst e3; subst dk1; subst e4
        simp [actPerm, orbitRep, hσ0, hσ1, v0, v1]
      · rw [ite_eq_right dk1] at h
        by_cases dk2 : m.i3 = m.j1
        · rw [ite_eq_left dk2] at h; cases h
          obtain ⟨σ, hσ0, hσ1⟩ := Perm.exists_map2 m.i1 m.j1 v0 v1 ne1 h01
          refine ⟨σ, ?_⟩; cases m; simp only at e2 e3 e4 dk2 hσ0 hσ1
          subst e2; subst e3; subst dk2; subst e4
          simp [actPerm, orbitRep, hσ0, hσ1, v0, v1]
        · rw [ite_eq_right dk2] at h; cases h
          obtain ⟨σ, hσ0, hσ1, hσ2⟩ := Perm.exists_map3 m.i1 m.j1 m.i3 v0 v1 v2 ne1 (Ne.symm dk2) dk1 h01 h12 h20
          refine ⟨σ, ?_⟩; cases m; simp only at e2 e3 e4 hσ0 hσ1 hσ2
          subst e2; subst e3; subst e4
          simp [actPerm, orbitRep, hσ0, hσ1, hσ2, v0, v1, v2]
    · rw [ite_eq_right c2] at h
      by_cases c3 : m.i1 ≠ m.j1 ∧ m.i3 = m.j1 ∧ m.j3 = m.i1 ∧ m.i2 = m.j2
      · rw [ite_eq_left c3] at h
        rcases c3 with ⟨ne1, e2, e3, e4⟩
        by_cases dk1 : m.i2 = m.i1
        · rw [ite_eq_left dk1] at h; cases h
          obtain ⟨σ, hσ0, hσ1⟩ := Perm.exists_map2 m.i1 m.j1 v0 v1 ne1 h01
          refine ⟨σ, ?_⟩; cases m; simp only at e2 e3 e4 dk1 hσ0 hσ1
          subst e2; subst e3; subst dk1; subst e4
          simp [actPerm, orbitRep, hσ0, hσ1, v0, v1]
        · rw [ite_eq_right dk1] at h
          by_cases dk2 : m.i2 = m.j1
          · rw [ite_eq_left dk2] at h; cases h
            obtain ⟨σ, hσ0, hσ1⟩ := Perm.exists_map2 m.i1 m.j1 v0 v1 ne1 h01
            refine ⟨σ, ?_⟩; cases m; simp only at e2 e3 e4 dk2 hσ0 hσ1
            subst e2; subst e3; subst dk2; subst e4
            simp [actPerm, orbitRep, hσ0, hσ1, v0, v1]
          · rw [ite_eq_right dk2] at h; cases h
            obtain ⟨σ, hσ0, hσ1, hσ2⟩ := Perm.exists_map3 m.i1 m.j1 m.i2 v0 v1 v2 ne1 (Ne.symm dk2) dk1 h01 h12 h20
            refine ⟨σ, ?_⟩; cases m; simp only at e2 e3 e4 hσ0 hσ1 hσ2
            subst e2; subst e3; subst e4
            simp [actPerm, orbitRep, hσ0, hσ1, hσ2, v0, v1, v2]
      · rw [ite_eq_right c3] at h
        by_cases c4 : m.i2 ≠ m.j2 ∧ m.i3 = m.j2 ∧ m.j3 = m.i2 ∧ m.i1 = m.j1
        · rw [ite_eq_left c4] at h
          rcases c4 with ⟨ne2, e2, e3, e4⟩
          by_cases dk1 : m.i1 = m.i2
          · rw [ite_eq_left dk1] at h; cases h
            obtain ⟨σ, hσ0, hσ1⟩ := Perm.exists_map2 m.i2 m.j2 v0 v1 ne2 h01
            refine ⟨σ, ?_⟩; cases m; simp only at e2 e3 e4 dk1 hσ0 hσ1
            subst e2; subst e3; subst dk1; subst e4
            simp [actPerm, orbitRep, hσ0, hσ1, v0, v1]
          · rw [ite_eq_right dk1] at h
            by_cases dk2 : m.i1 = m.j2
            · rw [ite_eq_left dk2] at h; cases h
              obtain ⟨σ, hσ0, hσ1⟩ := Perm.exists_map2 m.i2 m.j2 v0 v1 ne2 h01
              refine ⟨σ, ?_⟩; cases m; simp only at e2 e3 e4 dk2 hσ0 hσ1
              subst e2; subst e3; subst dk2; subst e4
              simp [actPerm, orbitRep, hσ0, hσ1, v0, v1]
            · rw [ite_eq_right dk2] at h; cases h
              obtain ⟨σ, hσ0, hσ1, hσ2⟩ := Perm.exists_map3 m.i2 m.j2 m.i1 v0 v1 v2 ne2 (Ne.symm dk2) dk1 h01 h12 h20
              refine ⟨σ, ?_⟩; cases m; simp only at e2 e3 e4 hσ0 hσ1 hσ2
              subst e2; subst e3; subst e4
              simp [actPerm, orbitRep, hσ0, hσ1, hσ2, v0, v1, v2]
        · rw [ite_eq_right c4] at h
          by_cases c5 : m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j2 ∧ m.j2 ≠ m.i1 ∧ m.i2 = m.j1 ∧ m.i3 = m.j2 ∧ m.j3 = m.i1
          · rw [ite_eq_left c5] at h; cases h
            rcases c5 with ⟨ne1, ne2, ne3, e1, e2, e3⟩
            obtain ⟨σ, hσ0, hσ1, hσ2⟩ := Perm.exists_map3 m.i1 m.j1 m.j2 v0 v1 v2 ne1 ne2 ne3 h01 h12 h20
            refine ⟨σ, ?_⟩; cases m; simp only at e1 e2 e3 hσ0 hσ1 hσ2
            subst e1; subst e2; subst e3
            simp [actPerm, orbitRep, hσ0, hσ1, hσ2, v0, v1, v2]
          · rw [ite_eq_right c5] at h
            by_cases c6 : m.i1 ≠ m.j1 ∧ m.j1 ≠ m.j3 ∧ m.j3 ≠ m.i1 ∧ m.i3 = m.j1 ∧ m.i2 = m.j3 ∧ m.j2 = m.i1
            · rw [ite_eq_left c6] at h; cases h
              rcases c6 with ⟨ne1, ne2, ne3, e1, e2, e3⟩
              obtain ⟨σ, hσ0, hσ1, hσ2⟩ := Perm.exists_map3 m.i1 m.j1 m.j3 v0 v1 v2 ne1 ne2 ne3 h01 h12 h20
              refine ⟨σ, ?_⟩; cases m; simp only at e1 e2 e3 hσ0 hσ1 hσ2
              subst e1; subst e2; subst e3
              simp [actPerm, orbitRep, hσ0, hσ1, hσ2, v0, v1, v2]
            · rw [ite_eq_right c6] at h; cases h

/-- Inverse of a permutation. -/
def Perm.inv {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

private theorem actPerm_comp {n : Nat} (τ σ : Perm n) (m : Monomial3 n) :
    actPerm (τ.comp σ) m = actPerm τ (actPerm σ m) := rfl

private theorem actPerm_inv_left {n : Nat} (σ : Perm n) (m : Monomial3 n) :
    actPerm σ.inv (actPerm σ m) = m := by
  cases m; simp [actPerm, Perm.inv, σ.left_inv]

/-- B2 (exact 16-orbit theorem for all `n ≥ 3`):
    two balanced monomials lie in the same `S_n`-orbit iff they have the same `Orbit16` label,
    every one of the 16 labels is realized, and `Orbit16` has cardinality `16 = 5 + 9 + 2`. -/
theorem orbits_eq_sixteen {n : Nat} (hn : 3 ≤ n) :
    (Orbit16.all.length = 16 ∧ Orbit16.all.Nodup ∧ ∀ o : Orbit16, o ∈ Orbit16.all) ∧
    (∀ o : Orbit16, ∃ m : Monomial3 n, IsBalanced m ∧ classifyOrbit m = some o) ∧
    (∀ m1 m2 : Monomial3 n, IsBalanced m1 → IsBalanced m2 →
      ((∃ σ : Perm n, actPerm σ m1 = m2) ↔ classifyOrbit m1 = classifyOrbit m2)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl, by decide, ?_⟩
    intro o; cases o <;> decide
  · intro o
    refine ⟨orbitRep hn o, ?_, orbitRep_classify hn o⟩
    exact (classifyOrbit_isSome_iff_balanced _).mp (by rw [orbitRep_classify hn o]; rfl)
  · intro m1 m2 hb1 hb2
    constructor
    · rintro ⟨σ, rfl⟩
      exact (classifyOrbit_perm_invariant σ m1).symm
    · intro hcl
      have hs1 := (classifyOrbit_isSome_iff_balanced m1).mpr hb1
      cases ho : classifyOrbit m1 with
      | none => rw [ho] at hs1; simp at hs1
      | some o =>
        rw [ho] at hcl
        obtain ⟨σ1, h1⟩ := exists_perm_to_orbitRep hn m1 o ho
        obtain ⟨σ2, h2⟩ := exists_perm_to_orbitRep hn m2 o hcl.symm
        refine ⟨σ2.inv.comp σ1, ?_⟩
        rw [actPerm_comp, h1, ← h2, actPerm_inv_left]

/-! ## C. Block restriction (general `m`, `n` with `3 m ≤ n`) -/

/-- Square `n × n` integer matrices. -/
abbrev IntMat (n : Nat) := Fin n → Fin n → Int

/-- The `m × m` matrix multiplication trilinear form `∑_{a,b,c : Fin m} A_{ab} B_{bc} C_{ca}`. -/
def matMulTrilinear {m : Nat} (A B C : IntMat m) : Int :=
  finSumZ m (fun a => finSumZ m (fun b => finSumZ m (fun c => A a b * B b c * C c a)))

/-- Forward distinct-triangle sum `Δ_+(X, Y, Z) = ∑_{i,j,k distinct} X_{ij} Y_{jk} Z_{ki}`. -/
def distinctTrianglePlus {n : Nat} (X Y Z : IntMat n) : Int :=
  finSumZ n (fun i => finSumZ n (fun j => finSumZ n (fun k =>
    if i ≠ j ∧ j ≠ k ∧ k ≠ i then X i j * Y j k * Z k i else 0)))

/-- Reverse distinct-triangle sum `Δ_-(X, Y, Z) = ∑_{i,j,k distinct} X_{ij} Z_{jk} Y_{ki}`. -/
def distinctTriangleMinus {n : Nat} (X Y Z : IntMat n) : Int :=
  finSumZ n (fun i => finSumZ n (fun j => finSumZ n (fun k =>
    if i ≠ j ∧ j ≠ k ∧ k ≠ i then X i j * Y k i * Z j k else 0)))

/-- Embed `A : IntMat m` into block `I × J` = `[0, m) × [m, 2m)` inside `Fin n` (`3 m ≤ n`). -/
def embedIJ {m n : Nat} (A : IntMat m) : IntMat n :=
  fun r c =>
    if hr : r.val < m then
      if hc : m ≤ c.val ∧ c.val < 2 * m then
        A ⟨r.val, hr⟩ ⟨c.val - m, by omega⟩
      else 0
    else 0

/-- Embed `B : IntMat m` into block `J × K` = `[m, 2m) × [2m, 3m)` inside `Fin n` (`3 m ≤ n`). -/
def embedJK {m n : Nat} (B : IntMat m) : IntMat n :=
  fun r c =>
    if hr : m ≤ r.val ∧ r.val < 2 * m then
      if hc : 2 * m ≤ c.val ∧ c.val < 3 * m then
        B ⟨r.val - m, by omega⟩ ⟨c.val - 2 * m, by omega⟩
      else 0
    else 0

/-- Embed `C : IntMat m` into block `K × I` = `[2m, 3m) × [0, m)` inside `Fin n` (`3 m ≤ n`). -/
def embedKI {m n : Nat} (C : IntMat m) : IntMat n :=
  fun r c =>
    if hr : 2 * m ≤ r.val ∧ r.val < 3 * m then
      if hc : c.val < m then
        C ⟨r.val - 2 * m, by omega⟩ ⟨c.val, hc⟩
      else 0
    else 0

/-- Sum of `f (start + 0) + ... + f (start + len - 1)` over `Nat`. -/
private def natSumZ (start : Nat) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | len + 1, f => f start + natSumZ (start + 1) len f

private theorem natSumZ_add (start a b : Nat) (f : Nat → Int) :
    natSumZ start (a + b) f = natSumZ start a f + natSumZ (start + a) b f := by
  induction a generalizing start with
  | zero => simp [natSumZ]
  | succ a ih =>
    have hsucc : a + 1 + b = (a + b) + 1 := by omega
    rw [hsucc, natSumZ, ih (start + 1), natSumZ]
    have hst : start + 1 + a = start + (a + 1) := by omega
    rw [hst]
    omega

private theorem natSumZ_eq_zero (start len : Nat) (f : Nat → Int)
    (h : ∀ t, start ≤ t → t < start + len → f t = 0) :
    natSumZ start len f = 0 := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
    rw [natSumZ, h start (Nat.le_refl _) (by omega), Int.zero_add]
    exact ih (start + 1) (fun t h1 h2 => h t (by omega) (by omega))

private theorem finSumZ_eq_natSumZ (start n : Nat) (f : Fin n → Int) (g : Nat → Int)
    (h : ∀ j : Fin n, f j = g (start + j.val)) :
    finSumZ n f = natSumZ start n g := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have h0 : f 0 = g start := by simpa using h 0
    rw [finSumZ, natSumZ, h0]
    congr 1
    exact ih (start + 1) (fun j => f j.succ) (fun j => by
      have hj := h j.succ
      have hst : start + 1 + j.val = start + (j.val + 1) := by omega
      rw [hst]
      exact hj)

/-- Restricting a `finSumZ n` to a contiguous block `[off, off + m)` when `f` vanishes outside it. -/
private theorem finSumZ_block_support {m n : Nat} (off : Nat) (hbound : off + m ≤ n)
    (f : Fin n → Int) (hzero : ∀ x : Fin n, ¬ (off ≤ x.val ∧ x.val < off + m) → f x = 0) :
    finSumZ n f = finSumZ m (fun a => f ⟨off + a.val, by omega⟩) := by
  let g : Nat → Int := fun t => if h : t < n then f ⟨t, h⟩ else 0
  have hfull : finSumZ n f = natSumZ 0 n g :=
    finSumZ_eq_natSumZ 0 n f g (fun x => by simp [g, x.isLt])
  have hblk : finSumZ m (fun a => f ⟨off + a.val, by omega⟩) = natSumZ off m g :=
    finSumZ_eq_natSumZ off m _ g (fun a => by
      have hlt : off + a.val < n := by omega
      simp [g, hlt])
  rw [hfull, hblk]
  have hdecomp : n = (off + m) + (n - (off + m)) := by omega
  rw [hdecomp, natSumZ_add 0 (off + m) (n - (off + m)) g, natSumZ_add 0 off m g]
  have hpre : natSumZ 0 off g = 0 := by
    apply natSumZ_eq_zero; intro t _ ht
    by_cases hlt : t < n
    · simp only [g, hlt, dite_true]; exact hzero ⟨t, hlt⟩ (by intro hc; dsimp at hc; omega)
    · simp [g, hlt]
  have hpost : natSumZ (0 + (off + m)) (n - (off + m)) g = 0 := by
    apply natSumZ_eq_zero; intro t ht _
    by_cases hlt : t < n
    · simp only [g, hlt, dite_true]; exact hzero ⟨t, hlt⟩ (by intro hc; dsimp at hc; omega)
    · simp [g, hlt]
  rw [hpre, hpost]
  simp

/-- C1 (forward distinct-triangle restriction, general `m`, `n` with `3 m ≤ n`):
    on `I × J, J × K, K × I`, the distinct-triangle sum `Δ_+` equals the `m × m`
    matrix multiplication trilinear form `∑_{a,b,c} A_{ab} B_{bc} C_{ca}`. -/
theorem block_restriction_trianglePlus {m n : Nat} (hn : 3 * m ≤ n) (A B C : IntMat m) :
    distinctTrianglePlus (embedIJ (n := n) A) (embedJK (n := n) B) (embedKI (n := n) C) =
      matMulTrilinear A B C := by
  unfold distinctTrianglePlus matMulTrilinear
  rw [finSumZ_block_support (m := m) (n := n) 0 (by omega)]
  · apply finSumZ_congr; intro a
    rw [finSumZ_block_support (m := m) (n := n) m (by omega)]
    · apply finSumZ_congr; intro b
      rw [finSumZ_block_support (m := m) (n := n) (2 * m) (by omega)]
      · apply finSumZ_congr; intro c
        have hne1 : (⟨0 + a.val, by omega⟩ : Fin n) ≠ ⟨m + b.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨m + b.val, by omega⟩ : Fin n) ≠ ⟨2 * m + c.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne3 : (⟨2 * m + c.val, by omega⟩ : Fin n) ≠ ⟨0 + a.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_left ⟨hne1, hne2, hne3⟩]
        have ha : 0 + a.val < m := by omega
        have hb : m ≤ m + b.val ∧ m + b.val < 2 * m := by omega
        have hc : 2 * m ≤ 2 * m + c.val ∧ 2 * m + c.val < 3 * m := by omega
        simp only [embedIJ, embedJK, embedKI, ha, hb, hc, and_self, dite_true]
        have ea : (⟨0 + a.val, ha⟩ : Fin m) = a := Fin.ext (by simp)
        have eb : (⟨m + b.val - m, by omega⟩ : Fin m) = b := Fin.ext (by simp)
        have ec : (⟨2 * m + c.val - 2 * m, by omega⟩ : Fin m) = c := Fin.ext (by simp)
        rw [ea, eb, ec]
      · intro k hk
        by_cases hcond : (⟨0 + a.val, by omega⟩ : Fin n) ≠ ⟨m + b.val, by omega⟩ ∧
                         (⟨m + b.val, by omega⟩ : Fin n) ≠ k ∧
                         k ≠ ⟨0 + a.val, by omega⟩
        · rw [ite_eq_left hcond]
          have hnot : ¬ (2 * m ≤ k.val ∧ k.val < 3 * m) := by omega
          simp [embedKI, hnot]
        · rw [ite_eq_right hcond]
    · intro j hj
      apply finSumZ_eq_zero; intro k
      by_cases hcond : (⟨0 + a.val, by omega⟩ : Fin n) ≠ j ∧ j ≠ k ∧ k ≠ ⟨0 + a.val, by omega⟩
      · rw [ite_eq_left hcond]
        have hnot : ¬ (m ≤ j.val ∧ j.val < 2 * m) := by omega
        simp [embedJK, hnot]
      · rw [ite_eq_right hcond]
  · intro i hi
    apply finSumZ_eq_zero; intro j
    apply finSumZ_eq_zero; intro k
    by_cases hcond : i ≠ j ∧ j ≠ k ∧ k ≠ i
    · rw [ite_eq_left hcond]
      have hnot : ¬ (i.val < m) := by omega
      simp [embedIJ, hnot]
    · rw [ite_eq_right hcond]

/-- C2 (reverse triangle vanishes, general `m`, `n`):
    on `I × J, J × K, K × I`, the opposite orientation `Δ_-` vanishes identically. -/
theorem block_restriction_triangleMinus_zero {m n : Nat} (A B C : IntMat m) :
    distinctTriangleMinus (embedIJ (n := n) A) (embedJK (n := n) B) (embedKI (n := n) C) = 0 := by
  unfold distinctTriangleMinus
  apply finSumZ_eq_zero; intro i
  apply finSumZ_eq_zero; intro j
  apply finSumZ_eq_zero; intro k
  split
  · by_cases hj : m ≤ j.val ∧ j.val < 2 * m
    · have hnot : ¬ (2 * m ≤ j.val ∧ j.val < 3 * m) := by omega
      simp [embedKI, hnot]
    · simp [embedIJ, hj]
  · rfl

/-- Evaluate a single trilinear monomial `m` on `(X, Y, Z)`. -/
def evalMonomial {n : Nat} (m : Monomial3 n) (X Y Z : IntMat n) : Int :=
  X m.i1 m.j1 * Y m.i2 m.j2 * Z m.i3 m.j3

/-- C3 (every loop or two-cycle invariant vanishes termwise on the disjoint blocks, general `m`, `n`):
    if `mon` is any three-loop or two-cycle+loop monomial (or `IsTriangleMinus`), its evaluation on
    `(embedIJ A, embedJK B, embedKI C)` is `0`. -/
theorem block_restriction_non_trianglePlus_zero {m n : Nat} (A B C : IntMat m)
    (mon : Monomial3 n)
    (h : IsThreeLoops mon ∨ IsTwoCycleXY mon ∨ IsTwoCycleXZ mon ∨ IsTwoCycleYZ mon ∨ IsTriangleMinus mon) :
    evalMonomial mon (embedIJ (n := n) A) (embedJK (n := n) B) (embedKI (n := n) C) = 0 := by
  unfold evalMonomial
  rcases h with ⟨h1, _, _⟩ | ⟨_, h2, h3, _⟩ | ⟨_, h2, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1, _, _⟩
  · -- Three loops: i1 = j1 forces embedIJ A i1 j1 = 0
    rw [h1]; unfold embedIJ
    by_cases hlt : mon.j1.val < m
    · have hnot : ¬ (m ≤ mon.j1.val ∧ mon.j1.val < 2 * m) := by omega
      simp [hlt, hnot]
    · simp [hlt]
  · -- Two-cycle XY: j2 = i1; embedIJ requires i1 < m while embedJK requires 2m ≤ j2
    rw [h3]; unfold embedIJ embedJK
    by_cases hlt : mon.i1.val < m
    · have hnot : ¬ (2 * m ≤ mon.i1.val ∧ mon.i1.val < 3 * m) := by omega
      simp [hlt, hnot]
    · simp [hlt]
  · -- Two-cycle XZ: i3 = j1; embedIJ requires j1 < 2m while embedKI requires 2m ≤ i3
    rw [h2]; unfold embedIJ embedKI
    by_cases hj : m ≤ mon.j1.val ∧ mon.j1.val < 2 * m
    · have hnot : ¬ (2 * m ≤ mon.j1.val ∧ mon.j1.val < 3 * m) := by omega
      simp [hj, hnot]
    · simp [hj]
  · -- Two-cycle YZ: i1 = j1 forces embedIJ A i1 j1 = 0
    rw [h1]; unfold embedIJ
    by_cases hlt : mon.j1.val < m
    · have hnot : ¬ (m ≤ mon.j1.val ∧ mon.j1.val < 2 * m) := by omega
      simp [hlt, hnot]
    · simp [hlt]
  · -- TriangleMinus: i3 = j1; embedIJ requires j1 < 2m while embedKI requires 2m ≤ i3
    rw [h1]; unfold embedIJ embedKI
    by_cases hj : m ≤ mon.j1.val ∧ mon.j1.val < 2 * m
    · have hnot : ¬ (2 * m ≤ mon.j1.val ∧ mon.j1.val < 3 * m) := by omega
      simp [hj, hnot]
    · simp [hj]

/-- C4 (swapping `Y` and `Z` blocks isolates `Δ_-`):
    putting `X` on `I × J`, `Y` on `K × I`, and `Z` on `J × K` yields `Δ_- = matMulTrilinear A B C`
    and `Δ_+ = 0`. -/
theorem block_restriction_swapped_isolates_triangleMinus {m n : Nat} (hn : 3 * m ≤ n)
    (A B C : IntMat m) :
    distinctTriangleMinus (embedIJ (n := n) A) (embedKI (n := n) C) (embedJK (n := n) B) =
      matMulTrilinear A B C ∧
    distinctTrianglePlus (embedIJ (n := n) A) (embedKI (n := n) C) (embedJK (n := n) B) = 0 := by
  have h1 : distinctTriangleMinus (embedIJ (n := n) A) (embedKI (n := n) C) (embedJK (n := n) B) =
      distinctTrianglePlus (embedIJ (n := n) A) (embedJK (n := n) B) (embedKI (n := n) C) := by
    unfold distinctTriangleMinus distinctTrianglePlus
    apply finSumZ_congr; intro i
    apply finSumZ_congr; intro j
    apply finSumZ_congr; intro k
    split
    · grind
    · rfl
  have h2 : distinctTrianglePlus (embedIJ (n := n) A) (embedKI (n := n) C) (embedJK (n := n) B) =
      distinctTriangleMinus (embedIJ (n := n) A) (embedJK (n := n) B) (embedKI (n := n) C) := by
    unfold distinctTrianglePlus distinctTriangleMinus
    apply finSumZ_congr; intro i
    apply finSumZ_congr; intro j
    apply finSumZ_congr; intro k
    split
    · grind
    · rfl
  exact ⟨by rw [h1]; exact block_restriction_trianglePlus hn A B C,
         by rw [h2]; exact block_restriction_triangleMinus_zero A B C⟩

/-! ## D. Counterexamples 1 and 2 (general `M, q > 0` and general `n`) -/

/-- Counterexample 1: trilinear observable `∑_{i : Fin M} ∑_{a : Fin q} u_{ia} v_{ia} w_{ia}`
    on `M` cells with `q` local ticks. -/
def cellDiagForm {M q : Nat} (u v w : Fin M → Fin q → Int) : Int :=
  finSumZ M (fun i => finSumZ q (fun a => u i a * v i a * w i a))

/-- Independent per-cell cyclic shift by `s : Fin M → Fin q` (for `0 < q`) and cell permutation `π : Perm M`. -/
def shiftCellArray {M q : Nat} (hq : 0 < q) (π : Perm M) (s : Fin M → Fin q)
    (u : Fin M → Fin q → Int) : Fin M → Fin q → Int :=
  fun i a => u (π.toFun i) ((Perm.cyclicShift hq (s i)).toFun a)

/-- D1 (Counterexample 1 invariance, general `M`, `q > 0`):
    `∑_{i,a} u_{ia} v_{ia} w_{ia}` is invariant under every independent per-cell cyclic shift `s`
    and simultaneous cell permutation `π`. -/
theorem counterexample1_invariant {M q : Nat} (hq : 0 < q) (π : Perm M) (s : Fin M → Fin q)
    (u v w : Fin M → Fin q → Int) :
    cellDiagForm (shiftCellArray hq π s u) (shiftCellArray hq π s v) (shiftCellArray hq π s w) =
      cellDiagForm u v w := by
  unfold cellDiagForm shiftCellArray
  have hinner : ∀ i : Fin M,
      finSumZ q (fun a =>
        u (π.toFun i) ((Perm.cyclicShift hq (s i)).toFun a) *
        v (π.toFun i) ((Perm.cyclicShift hq (s i)).toFun a) *
        w (π.toFun i) ((Perm.cyclicShift hq (s i)).toFun a)) =
      finSumZ q (fun a => u (π.toFun i) a * v (π.toFun i) a * w (π.toFun i) a) := by
    intro i
    exact finSumZ_perm (Perm.cyclicShift hq (s i))
      (fun a => u (π.toFun i) a * v (π.toFun i) a * w (π.toFun i) a)
  rw [finSumZ_congr M _ _ hinner]
  exact finSumZ_perm π (fun i => finSumZ q (fun a => u i a * v i a * w i a))

/-- Helper: `t < M * q → t / q < M`. -/
private theorem div_lt_of_lt_mul_right {t M q : Nat} (h : t < M * q) : t / q < M :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm M q ▸ h)

/-- Flatten a `Fin M → Fin q → Int` array to a vector of length `M * q`. -/
def flattenCell {M q : Nat} (hq : 0 < q) (u : Fin M → Fin q → Int) : Fin (M * q) → Int :=
  fun idx => u ⟨idx.val / q, div_lt_of_lt_mul_right idx.isLt⟩ ⟨idx.val % q, Nat.mod_lt idx.val hq⟩

/-- Diagonal tensor contraction of length `d`: `∑_{idx : Fin d} a_idx * b_idx * c_idx`. -/
def diagForm (d : Nat) (a b c : Fin d → Int) : Int :=
  finSumZ d (fun idx => a idx * b idx * c idx)

/-- Helper with offset `off`: `∑_{i < k} ∑_{a < q} f(off + i, a) = natSumZ (off * q) (k * q) g`. -/
private theorem finSumZ_mul_flatten_aux (M q : Nat) (hq : 0 < q) (f : Fin M → Fin q → Int) :
    ∀ (k off : Nat) (hbound : off + k ≤ M),
      finSumZ k (fun i => finSumZ q (fun a => f ⟨off + i.val, by omega⟩ a)) =
        natSumZ (off * q) (k * q) (fun t =>
          if h : t < M * q then
            f ⟨t / q, div_lt_of_lt_mul_right h⟩ ⟨t % q, Nat.mod_lt t hq⟩
          else 0) := by
  intro k
  induction k with
  | zero => intro off _; simp [finSumZ, natSumZ]
  | succ k ih =>
    intro off hbound
    rw [finSumZ]
    have hmul : (k + 1) * q = q + k * q := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, natSumZ_add (off * q) q (k * q)]
    have hhead : finSumZ q (fun a => f ⟨off + 0, by omega⟩ a) =
        natSumZ (off * q) q (fun t =>
          if h : t < M * q then
            f ⟨t / q, div_lt_of_lt_mul_right h⟩ ⟨t % q, Nat.mod_lt t hq⟩
          else 0) := by
      apply finSumZ_eq_natSumZ (off * q) q
      intro a
      have hlt : off * q + a.val < M * q := by
        calc off * q + a.val < off * q + q := Nat.add_lt_add_left a.isLt _
          _ = (off + 1) * q := by rw [Nat.succ_mul]
          _ ≤ M * q := Nat.mul_le_mul_right q (by omega)
      simp only [hlt, dite_true]
      have hdiv : (off * q + a.val) / q = off := by
        rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
      have hmod : (off * q + a.val) % q = a.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
      congr 1
      · apply Fin.ext; simp [hdiv]
      · apply Fin.ext; exact hmod.symm
    have htail : finSumZ k (fun j => finSumZ q (fun a => f ⟨off + j.succ.val, by omega⟩ a)) =
        natSumZ (off * q + q) (k * q) (fun t =>
          if h : t < M * q then
            f ⟨t / q, div_lt_of_lt_mul_right h⟩ ⟨t % q, Nat.mod_lt t hq⟩
          else 0) := by
      have hstep : off * q + q = (off + 1) * q := by rw [Nat.succ_mul]
      rw [hstep, ← ih (off + 1) (by omega)]
      apply finSumZ_congr; intro j
      apply finSumZ_congr; intro a
      congr 1
      apply Fin.ext; simp only [Fin.val_succ]; omega
    simp only [Fin.val_zero]
    rw [hhead, htail]

/-- D1 (Counterexample 1 is a diagonal tensor with `M * q` terms, general `M`, `q > 0`). -/
theorem counterexample1_is_diagonal_tensor {M q : Nat} (hq : 0 < q)
    (u v w : Fin M → Fin q → Int) :
    cellDiagForm u v w = diagForm (M * q) (flattenCell hq u) (flattenCell hq v) (flattenCell hq w) := by
  unfold cellDiagForm diagForm flattenCell
  have h1 := finSumZ_mul_flatten_aux M q hq (fun i a => u i a * v i a * w i a) M 0 (by omega)
  simp only [Nat.zero_add, Nat.zero_mul] at h1
  have h2 : finSumZ (M * q) (fun idx =>
      u ⟨idx.val / q, div_lt_of_lt_mul_right idx.isLt⟩ ⟨idx.val % q, Nat.mod_lt idx.val hq⟩ *
      v ⟨idx.val / q, div_lt_of_lt_mul_right idx.isLt⟩ ⟨idx.val % q, Nat.mod_lt idx.val hq⟩ *
      w ⟨idx.val / q, div_lt_of_lt_mul_right idx.isLt⟩ ⟨idx.val % q, Nat.mod_lt idx.val hq⟩) =
      natSumZ 0 (M * q) (fun t =>
        if h : t < M * q then
          u ⟨t / q, div_lt_of_lt_mul_right h⟩ ⟨t % q, Nat.mod_lt t hq⟩ *
          v ⟨t / q, div_lt_of_lt_mul_right h⟩ ⟨t % q, Nat.mod_lt t hq⟩ *
          w ⟨t / q, div_lt_of_lt_mul_right h⟩ ⟨t % q, Nat.mod_lt t hq⟩
        else 0) :=
    finSumZ_eq_natSumZ 0 (M * q) _ _ (fun idx => by simp [idx.isLt])
  rw [h2, ← h1]

/-- Full trilinear trace `∑_{i,j,k : Fin n} X_{ij} Y_{jk} Z_{ki}`. -/
def fullTrace3 {n : Nat} (X Y Z : IntMat n) : Int :=
  finSumZ n (fun i => finSumZ n (fun j => finSumZ n (fun k => X i j * Y j k * Z k i)))

/-- Integer inner product `∑_{i : Fin n} a_i * b_i`. -/
def dotZ {n : Nat} (a b : Fin n → Int) : Int :=
  finSumZ n (fun i => a i * b i)

/-- D2 (Counterexample 2, general `n`):
    for rank-1 arrays `X_{ij} = u_i ubar_j`, `Y_{jk} = v_j vbar_k`, `Z_{ki} = w_k wbar_i`,
    the trilinear trace `∑_{i,j,k} X_{ij} Y_{jk} Z_{ki}` factorises as the product of three
    inner products `(ubar · v)(vbar · w)(wbar · u)`. -/
theorem counterexample2_rank_one_factorises {n : Nat}
    (u ubar v vbar w wbar : Fin n → Int) :
    fullTrace3 (fun i j => u i * ubar j) (fun j k => v j * vbar k) (fun k i => w k * wbar i) =
      dotZ ubar v * dotZ vbar w * dotZ wbar u := by
  unfold fullTrace3 dotZ
  have hinner1 : ∀ i j : Fin n,
      finSumZ n (fun k => (u i * ubar j) * (v j * vbar k) * (w k * wbar i)) =
        (wbar i * u i) * (ubar j * v j) * finSumZ n (fun k => vbar k * w k) := by
    intro i j
    rw [← finSumZ_mul_left]
    apply finSumZ_congr; intro k; grind
  simp only [hinner1]
  let S3 : Int := finSumZ n (fun k => vbar k * w k)
  let S2 : Int := finSumZ n (fun j => ubar j * v j)
  have hinner2 : ∀ i : Fin n,
      finSumZ n (fun j => (wbar i * u i) * (ubar j * v j) * S3) =
        (wbar i * u i) * (S2 * S3) := by
    intro i
    calc
      finSumZ n (fun j => (wbar i * u i) * (ubar j * v j) * S3)
          = finSumZ n (fun j => (wbar i * u i) * (ubar j * v j)) * S3 :=
            finSumZ_mul_right n _ S3
      _ = ((wbar i * u i) * finSumZ n (fun j => ubar j * v j)) * S3 := by
            rw [finSumZ_mul_left]
      _ = (wbar i * u i) * (S2 * S3) := by dsimp only [S2]; grind
  change finSumZ n (fun i => finSumZ n (fun j => (wbar i * u i) * (ubar j * v j) * S3)) =
    S2 * S3 * finSumZ n (fun i => wbar i * u i)
  simp only [hinner2]
  rw [finSumZ_mul_right]
  grind

/-- Finite sum of a `Rat`-valued function over `Fin n`. -/
def finSumQ : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + finSumQ n (fun j => f j.succ)

private theorem finSumQ_congr (n : Nat) (f g : Fin n → Rat) (h : ∀ j, f j = g j) :
    finSumQ n f = finSumQ n g := by
  have hfg : f = g := funext h
  rw [hfg]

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

/-- Rational trilinear trace `∑_{i,j,k : Fin n} X_{ij} Y_{jk} Z_{ki}`. -/
def fullTrace3Q {n : Nat} (X Y Z : Fin n → Fin n → Rat) : Rat :=
  finSumQ n (fun i => finSumQ n (fun j => finSumQ n (fun k => X i j * Y j k * Z k i)))

/-- Rational inner product `∑_{i : Fin n} a_i * b_i`. -/
def dotQ {n : Nat} (a b : Fin n → Rat) : Rat :=
  finSumQ n (fun i => a i * b i)

/-- D2 (Counterexample 2 over `Rat`, general `n`):
    rational version of the rank-1 factorisation identity. -/
theorem counterexample2_rank_one_factorises_rat {n : Nat}
    (u ubar v vbar w wbar : Fin n → Rat) :
    fullTrace3Q (fun i j => u i * ubar j) (fun j k => v j * vbar k) (fun k i => w k * wbar i) =
      dotQ ubar v * dotQ vbar w * dotQ wbar u := by
  unfold fullTrace3Q dotQ
  have hinner1 : ∀ i j : Fin n,
      finSumQ n (fun k => (u i * ubar j) * (v j * vbar k) * (w k * wbar i)) =
        (wbar i * u i) * (ubar j * v j) * finSumQ n (fun k => vbar k * w k) := by
    intro i j
    rw [← finSumQ_mul_left]
    apply finSumQ_congr; intro k; grind
  simp only [hinner1]
  let S3 : Rat := finSumQ n (fun k => vbar k * w k)
  let S2 : Rat := finSumQ n (fun j => ubar j * v j)
  have hinner2 : ∀ i : Fin n,
      finSumQ n (fun j => (wbar i * u i) * (ubar j * v j) * S3) =
        (wbar i * u i) * (S2 * S3) := by
    intro i
    calc
      finSumQ n (fun j => (wbar i * u i) * (ubar j * v j) * S3)
          = finSumQ n (fun j => (wbar i * u i) * (ubar j * v j)) * S3 :=
            finSumQ_mul_right n _ S3
      _ = ((wbar i * u i) * finSumQ n (fun j => ubar j * v j)) * S3 := by
            rw [finSumQ_mul_left]
      _ = (wbar i * u i) * (S2 * S3) := by dsimp only [S2]; grind
  change finSumQ n (fun i => finSumQ n (fun j => (wbar i * u i) * (ubar j * v j) * S3)) =
    S2 * S3 * finSumQ n (fun i => wbar i * u i)
  simp only [hinner2]
  rw [finSumQ_mul_right]
  grind

/-! ## E. All-distinct loop tensor `4 D = (n - 2) s^{⊗3} - ∑_i (s - 2 e_i)^{⊗3}` (general `n`) -/

/-- The all-distinct loop tensor `D(i, j, k) = 1` if `i, j, k` are pairwise distinct, else `0`. -/
def distinctLoopD {n : Nat} (i j k : Fin n) : Int :=
  if i ≠ j ∧ j ≠ k ∧ k ≠ i then 1 else 0

/-- Entry `(s - 2 e_t)_x = 1 - 2 δ_{t, x}` where `s = (1, ..., 1)`. -/
def sMinus2e {n : Nat} (t x : Fin n) : Int :=
  1 - 2 * (if t = x then (1 : Int) else 0)

/-- E1 (three arithmetic coefficient identities in `n`):
    expanding `(n - 2) s^{⊗3} - ∑_t (s - 2 e_t)^{⊗3}` yields coefficient `4` on distinct triples,
    `0` on two-equal triples, and `0` on all-equal triples for every integer `n`. -/
theorem distinctLoopD_coeff_identities (n : Int) :
    ((n - 2) - ((n - 3) * 1 + 3 * (-1)) = 4) ∧
    ((n - 2) - ((n - 2) * 1 + 1 * 1 + 1 * (-1)) = 0) ∧
    ((n - 2) - ((n - 1) * 1 + 1 * (-1)) = 0) := by
  omega

/-- E2 (entrywise identity for general `n`):
    `4 D(i, j, k) = (n - 2) - ∑_{t : Fin n} (s - 2 e_t)_i (s - 2 e_t)_j (s - 2 e_t)_k`
    for every `n : Nat` and every `i, j, k : Fin n`. -/
theorem distinctLoopD_entrywise_identity {n : Nat} (i j k : Fin n) :
    4 * distinctLoopD i j k =
      ((n : Int) - 2) - finSumZ n (fun t => sMinus2e t i * sMinus2e t j * sMinus2e t k) := by
  let di : Fin n → Int := fun t => if t = i then 1 else 0
  let dj : Fin n → Int := fun t => if t = j then 1 else 0
  let dk : Fin n → Int := fun t => if t = k then 1 else 0
  have hexpand : ∀ t : Fin n,
      sMinus2e t i * sMinus2e t j * sMinus2e t k =
        (1 + ((-2) * di t + ((-2) * dj t + (-2) * dk t))) +
        ((4 * (di t * dj t) + 4 * (dj t * dk t)) +
         (4 * (dk t * di t) + (-8) * (di t * dj t * dk t))) := by
    intro t; unfold sMinus2e; dsimp only [di, dj, dk]; grind
  rw [finSumZ_congr n _ _ hexpand]
  rw [finSumZ_add, finSumZ_add, finSumZ_add, finSumZ_add, finSumZ_add, finSumZ_add, finSumZ_add]
  rw [finSumZ_mul_left, finSumZ_mul_left, finSumZ_mul_left,
      finSumZ_mul_left, finSumZ_mul_left, finSumZ_mul_left, finSumZ_mul_left]
  rw [finSumZ_const n 1]
  have hi : finSumZ n di = 1 := finSumZ_delta_left i
  have hj : finSumZ n dj = 1 := finSumZ_delta_left j
  have hk : finSumZ n dk = 1 := finSumZ_delta_left k
  have hij : finSumZ n (fun t => di t * dj t) = if i = j then 1 else 0 := finSumZ_delta2 i j
  have hjk : finSumZ n (fun t => dj t * dk t) = if j = k then 1 else 0 := finSumZ_delta2 j k
  have hki : finSumZ n (fun t => dk t * di t) = if k = i then 1 else 0 := finSumZ_delta2 k i
  have hijk : finSumZ n (fun t => di t * dj t * dk t) = if i = j ∧ j = k then 1 else 0 :=
    finSumZ_delta3 i j k
  rw [hi, hj, hk, hij, hjk, hki, hijk]
  unfold distinctLoopD
  by_cases eij : i = j
  · subst eij
    by_cases ejk : i = k
    · subst ejk; simp; omega
    · simp [ejk, Ne.symm ejk]; omega
  · by_cases ejk : j = k
    · subst ejk; simp [eij, Ne.symm eij]; omega
    · by_cases eki : k = i
      · subst eki; simp [eij, ejk]; omega
      · simp [eij, ejk, eki]; omega

/-! ## F. Slot arithmetic as rational-exponent identities over `Rat` -/

/-- Slot-count exponent of `T_ν / T_L = R^1` in Reynolds number `R`. -/
def slotExp_Tnu_TL : Rat := 1

/-- Slot-count exponent of `T_L / τ_η = R^(1/2)` in Reynolds number `R`. -/
def slotExp_TL_tauEta : Rat := 1 / 2

/-- Slot-count exponent of `T_ν / τ_η = R^(3/2)` in Reynolds number `R`. -/
def slotExp_Tnu_tauEta : Rat := 3 / 2

/-- Matrix-multiplication exponent `ω = 9 / 4`. -/
def omegaNineFourths : Rat := 9 / 4

/-- Pair-count (one-leg cut) exponent `2`. -/
def pairsExponent : Rat := 2

/-- F1 (ratio composition and K41 octave check):
    `(T_ν / T_L) * (T_L / τ_η) = T_ν / τ_η` gives `1 + 1/2 = 3/2`,
    and K41 last octave `J = (3/4) log_2 R` gives `(2/3) * (3/4) = 1/2` (turnover ratio)
    and `3 * (3/4) = 9/4` (box count exponent). -/
theorem slot_ratio_composition :
    slotExp_Tnu_TL + slotExp_TL_tauEta = slotExp_Tnu_tauEta ∧
    (2 / 3 : Rat) * (3 / 4 : Rat) = slotExp_TL_tauEta ∧
    (3 : Rat) * (3 / 4 : Rat) = omegaNineFourths := by
  unfold slotExp_Tnu_TL slotExp_TL_tauEta slotExp_Tnu_tauEta omegaNineFourths
  grind

/-- F2 (cost exponents):
    identifying slot count with matrix side `n`, the cost exponents `(9/4) * {1, 1/2, 3/2}`
    equal `9/4`, `9/8`, and `27/8`. -/
theorem slot_cost_exponents :
    omegaNineFourths * slotExp_Tnu_TL = 9 / 4 ∧
    omegaNineFourths * slotExp_TL_tauEta = 9 / 8 ∧
    omegaNineFourths * slotExp_Tnu_tauEta = 27 / 8 := by
  unfold omegaNineFourths slotExp_Tnu_TL slotExp_TL_tauEta slotExp_Tnu_tauEta
  grind

/-- F3 (excess over pairs):
    pairs exponent `2` against cost exponent `9/4` gives excess `1/4`;
    for any nonzero slot exponent `e`, the relative excess `(ω e - 2 e) / e` is `1/4`. -/
theorem slot_pairs_excess :
    omegaNineFourths - pairsExponent = 1 / 4 ∧
    ∀ e : Rat, e ≠ 0 → (omegaNineFourths * e - pairsExponent * e) / e = 1 / 4 := by
  unfold omegaNineFourths pairsExponent
  refine ⟨by grind, ?_⟩
  intro e he
  grind

end ClockTheorem

#print axioms ClockTheorem.finSumZ_perm
#print axioms ClockTheorem.phaseShift_eq_dot_weight
#print axioms ClockTheorem.gauge_invariant_iff_weight_zero
#print axioms ClockTheorem.isBalanced_iff_outDeg_eq_inDeg
#print axioms ClockTheorem.offDiag_balanced_iff_triangles
#print axioms ClockTheorem.triangle_orientations_disjoint
#print axioms ClockTheorem.balanced_iff_classes
#print axioms ClockTheorem.isBalancedBool_eq_true_iff
#print axioms ClockTheorem.countBalanced_formula
#print axioms ClockTheorem.countOffDiagBalanced_formula
#print axioms ClockTheorem.classifyOrbit_isSome_iff_balanced
#print axioms ClockTheorem.classifyOrbit_perm_invariant
#print axioms ClockTheorem.orbitRep_classify
#print axioms ClockTheorem.orbits_eq_sixteen
#print axioms ClockTheorem.block_restriction_trianglePlus
#print axioms ClockTheorem.block_restriction_triangleMinus_zero
#print axioms ClockTheorem.block_restriction_non_trianglePlus_zero
#print axioms ClockTheorem.block_restriction_swapped_isolates_triangleMinus
#print axioms ClockTheorem.counterexample1_invariant
#print axioms ClockTheorem.counterexample1_is_diagonal_tensor
#print axioms ClockTheorem.counterexample2_rank_one_factorises
#print axioms ClockTheorem.counterexample2_rank_one_factorises_rat
#print axioms ClockTheorem.distinctLoopD_coeff_identities
#print axioms ClockTheorem.distinctLoopD_entrywise_identity
#print axioms ClockTheorem.slot_ratio_composition
#print axioms ClockTheorem.slot_cost_exponents
#print axioms ClockTheorem.slot_pairs_excess

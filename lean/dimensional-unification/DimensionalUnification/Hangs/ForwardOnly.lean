import DimensionalUnification.Hangs.Record

/-!
# With energy never negative, the primes are the parts, and records come as near to perfect as we like

`Levels` takes the whole's states to wind forwards only: its levels are the whole numbers `n`, with energy `log n`, which is never
negative. This file says what that does to records.

**The parts.** Whether a state holds a record depends on which modes count as separate (`Record`). `parts_are_primes`: a relabelling of the
levels that keeps products, and can be taken back, takes each prime to a prime. So the primes are the parts, and `p q` is not one
(`composite_not_part`).

**No record is perfect.** `product_coef`, `no_zero_product`: lowest energies add, so two states of the forward whole whose product is zero
everywhere are not both nonzero. `never`: so none of them lies inside a telling set, and none has holders that are exactly ready
(`ready_tells`). The exact statements of `Record` are about a limit. (For one mode this is a case of a theorem of F. and M. Riesz.)

**But as near as we like.** `forward_near`: any state is within `ε` of the forward whole, once its levels are all raised by one factor `m`.
That costs the energy `log m` and does not change where the state is zero. `forward_record`: so for every `δ > 0` a state of the forward whole
has a view within `δ` of a full record, with entropy within `δ` of `d log N`. `view_entropy` bounds the entropy of any record that is not
perfect.

**Taken.** That the whole's states wind forwards only, and that waves multiply, so a relabelling has to keep products. A division into
parts that does not keep products is not ruled out. **Not shown.** How much energy a given nearness costs: `m` is found by density
(Stone and Weierstrass), with no rate.
-/

namespace DimensionalUnification.ForwardOnly

open MeasureTheory Matrix Function
open DimensionalUnification.Whole DimensionalUnification.WholeRecord DimensionalUnification.WholeCut
open DimensionalUnification.S0 DimensionalUnification.Record DimensionalUnification.Levels
open scoped ComplexOrder
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-! ## The parts -/

/-- **THEOREM** (the parts are the primes). -/
theorem parts_are_primes (f : ℕ ≃* ℕ) {p : ℕ} (hp : p.Prime) : (f p).Prime :=
  (Nat.irreducible_iff_nat_prime _).1 ((MulEquiv.irreducible_iff f).2 hp)

/-- The composite mode is not a part. -/
theorem composite_not_part (p q : Nat.Primes) (f : ℕ ≃* ℕ) : f q ≠ p * q := fun h =>
  Nat.not_prime_mul p.2.one_lt.ne' q.2.one_lt.ne' (h ▸ parts_are_primes f q.2)

/-! ## The forward whole -/

theorem memLp_level (n : ℕ) : MemLp (level n) 2 haar := (level n).continuous.memLp_top_of_hasCompactSupport
  (HasCompactSupport.of_compactSpace _) haar |>.mono_exponent le_top

/-- The level `n` as a state. -/
def lev (n : ℕ) : Lp ℂ 2 haar := (memLp_level n).toLp

/-- **The forward whole**: the states made of levels with whole numbers, and their limits. -/
def forward : Submodule ℂ (Lp ℂ 2 haar) := (Submodule.span ℂ (lev '' {n | n ≠ 0})).topologicalClosure

/-- How much of the level `n` there is in a state. -/
def coef (n : ℕ) : Lp ℂ 2 haar →L[ℂ] ℂ := innerSL ℂ (lev n)

theorem coef_lev {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : coef m (lev n) = if m = n then 1 else 0 := by
  change ⟪lev m, lev n⟫_ℂ = _
  rw [L2.inner_def, ← ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl), ← level_orthonormal hn hm]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_level m).coeFn_toLp, (memLp_level n).coeFn_toLp] with θ h1 h2
  change ⟪(memLp_level m).toLp _ θ, (memLp_level n).toLp _ θ⟫_ℂ = _
  rw [h1, h2]
  simp

/-- A state of the forward whole with none of the levels is zero. -/
theorem eq_zero_of_coef {F : Lp ℂ 2 haar} (hF : F ∈ forward) (h : ∀ n ≠ 0, coef n F = 0) : F = 0 := by
  have e : Set.EqOn (innerSL ℂ F) (0 : Lp ℂ 2 haar →L[ℂ] ℂ) (closure (Submodule.span ℂ (lev '' {n | n ≠ 0}))) := by
    refine ContinuousLinearMap.eqOn_closure_span ?_
    rintro _ ⟨n, hn, rfl⟩
    change ⟪F, lev n⟫_ℂ = 0
    rw [← inner_conj_symm, show ⟪lev n, F⟫_ℂ = 0 from h n hn, map_zero]
  exact inner_self_eq_zero.1 (e hF)

theorem memLp_twist (F : Lp ℂ 2 haar) (n : ℕ) : MemLp (fun θ => conj (F θ) * level n θ) 2 haar := by
  refine (Lp.memLp F).of_le ((Lp.aestronglyMeasurable F).star.mul (level n).continuous.aestronglyMeasurable) (.of_forall fun θ => ?_)
  have : ‖level n θ‖ = 1 := by
    have h := level_norm n θ
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)
  rw [norm_mul, this, mul_one, RCLike.norm_conj]

/-- How much of the level `n` there is in the product of two states. -/
def prodCoef (n : ℕ) (F : Lp ℂ 2 haar) : Lp ℂ 2 haar →L[ℂ] ℂ := innerSL ℂ (memLp_twist F n).toLp

theorem prodCoef_eq (n : ℕ) (F G : Lp ℂ 2 haar) : prodCoef n F G = ∫ θ, F θ * G θ * conj (level n θ) ∂haar := by
  change ⟪(memLp_twist F n).toLp, G⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_twist F n).coeFn_toLp] with θ h
  change ⟪(memLp_twist F n).toLp _ θ, G θ⟫_ℂ = _
  rw [h]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
  ring

theorem prodCoef_symm (n : ℕ) (F G : Lp ℂ 2 haar) : prodCoef n F G = prodCoef n G F := by
  rw [prodCoef_eq, prodCoef_eq]
  simp only [mul_comm (F _)]

theorem prodCoef_lev {a b n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0) :
    prodCoef n (lev a) (lev b) = if a * b = n then 1 else 0 := by
  rw [prodCoef_eq, ← level_orthonormal (mul_ne_zero ha hb) hn]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_level a).coeFn_toLp, (memLp_level b).coeFn_toLp] with θ h1 h2
  change (memLp_level a).toLp _ θ * (memLp_level b).toLp _ θ * _ = _
  rw [h1, h2, level_mul ha hb]

/-- **THEOREM** (levels multiply, and so energies add). -/
theorem product_coef {F G : Lp ℂ 2 haar} (hF : F ∈ forward) (hG : G ∈ forward) {n : ℕ} (hn : n ≠ 0) :
    prodCoef n F G = ∑ x ∈ n.divisorsAntidiagonal, coef x.1 F * coef x.2 G := by
  have pos : ∀ x ∈ n.divisorsAntidiagonal, x.1 ≠ 0 ∧ x.2 ≠ 0 := fun x hx =>
    mul_ne_zero_iff.1 ((Nat.mem_divisorsAntidiagonal.1 hx).1 ▸ hn)
  have one : ∀ {a : ℕ}, a ≠ 0 → ∀ {G : Lp ℂ 2 haar}, G ∈ forward →
      prodCoef n (lev a) G = ∑ x ∈ n.divisorsAntidiagonal, coef x.1 (lev a) * coef x.2 G := fun {a} ha {G} hG => by
    have e : Set.EqOn (prodCoef n (lev a)) (∑ x ∈ n.divisorsAntidiagonal, coef x.1 (lev a) • coef x.2 : Lp ℂ 2 haar →L[ℂ] ℂ)
        (closure (Submodule.span ℂ (lev '' {n | n ≠ 0}))) := by
      refine ContinuousLinearMap.eqOn_closure_span ?_
      rintro _ ⟨b, hb, rfl⟩
      rw [prodCoef_lev ha hb hn, _root_.sum_apply]
      simp only [_root_.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun x hx => by rw [coef_lev (pos x hx).1 ha, coef_lev (pos x hx).2 hb]]
      by_cases h : a * b = n
      · rw [ite_eq_left h, Finset.sum_eq_single (a, b)]
        · simp
        · intro x _ hx
          by_cases h1 : x.1 = a
          · have h2 : x.2 ≠ b := fun h2 => hx (Prod.ext h1 h2)
            simp [h2]
          · simp [h1]
        · exact fun hx => absurd (Nat.mem_divisorsAntidiagonal.2 ⟨h, hn⟩) hx
      · rw [ite_eq_right h, Finset.sum_eq_zero]
        intro x hx
        by_cases h1 : x.1 = a
        · have h2 : x.2 ≠ b := fun h2 => h (by rw [← h1, ← h2]; exact (Nat.mem_divisorsAntidiagonal.1 hx).1)
          simp [h2]
        · simp [h1]
    have := e hG
    rwa [_root_.sum_apply] at this
  have e : Set.EqOn (prodCoef n G) (∑ x ∈ n.divisorsAntidiagonal, coef x.2 G • coef x.1 : Lp ℂ 2 haar →L[ℂ] ℂ)
      (closure (Submodule.span ℂ (lev '' {n | n ≠ 0}))) := by
    refine ContinuousLinearMap.eqOn_closure_span ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [prodCoef_symm, one ha hG, _root_.sum_apply]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have := e hF
  rw [_root_.sum_apply] at this
  rw [prodCoef_symm, this]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **THEOREM** (lowest energies add). Two states of the forward whole whose product is zero are not both nonzero. -/
theorem no_zero_product {F G : Lp ℂ 2 haar} (hF : F ∈ forward) (hG : G ∈ forward) (h : ∀ᵐ θ ∂haar, F θ * G θ = 0) :
    F = 0 ∨ G = 0 := by
  classical
  by_contra! hne
  have low : ∀ {F : Lp ℂ 2 haar}, F ∈ forward → F ≠ 0 → ∃ a, (a ≠ 0 ∧ coef a F ≠ 0) ∧ ∀ m < a, m ≠ 0 → coef m F = 0 :=
    fun {F} hF h0 => by
      have ex : ∃ a, a ≠ 0 ∧ coef a F ≠ 0 := by
        by_contra! h
        exact h0 (eq_zero_of_coef hF h)
      exact ⟨Nat.find ex, Nat.find_spec ex, fun m hm h1 => by_contra fun h2 => Nat.find_min ex hm ⟨h1, h2⟩⟩
  obtain ⟨a, ⟨ha, hFa⟩, hFlow⟩ := low hF hne.1
  obtain ⟨b, ⟨hb, hGb⟩, hGlow⟩ := low hG hne.2
  have hab := mul_ne_zero ha hb
  have h0 : prodCoef (a * b) F G = 0 := by
    rw [prodCoef_eq, integral_eq_zero_of_ae]
    filter_upwards [h] with θ hθ
    rw [hθ, zero_mul, Pi.zero_apply]
  rw [product_coef hF hG hab, Finset.sum_eq_single (a, b)] at h0
  · exact mul_ne_zero hFa hGb h0
  · intro x hx hxne
    obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (hx1 ▸ hab)
    rcases lt_trichotomy x.1 a with hlt | heq | hgt
    · rw [hFlow _ hlt h1, zero_mul]
    · exact absurd (Prod.ext heq (Nat.eq_of_mul_eq_mul_left ha.bot_lt (heq ▸ hx1))) hxne
    · have : x.2 < b := by
        by_contra! hle
        exact absurd hx1 (Nat.mul_lt_mul_of_lt_of_le hgt hle h2.bot_lt).ne'
      rw [hGlow _ this h2, mul_zero]
  · exact fun hx => absurd (Nat.mem_divisorsAntidiagonal.2 ⟨rfl, hab⟩) hx

/-- Every phase turned by a fixed amount. -/
def turned (u : State) : Lp ℂ 2 haar →ₗᵢ[ℂ] Lp ℂ 2 haar :=
  Lp.compMeasurePreservingₗᵢ ℂ (u + ·) (measurePreserving_add_left haar u)

theorem turned_toLp (u : State) {ψ : State → ℂ} (h : MemLp ψ 2 haar) :
    turned u h.toLp = (h.comp_measurePreserving (measurePreserving_add_left haar u)).toLp :=
  Lp.toLp_compMeasurePreserving h _

/-- A turn keeps the forward whole. -/
theorem turned_forward (u : State) {F : Lp ℂ 2 haar} (hF : F ∈ forward) : turned u F ∈ forward := by
  have h : forward ≤ forward.comap (turned u).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (turned u).continuous)
    rintro _ ⟨n, hn, rfl⟩
    have e : turned u (lev n) = level n u • lev n := by
      rw [lev, turned_toLp, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (.of_forall fun θ => level_add n u θ)
    change turned u (lev n) ∈ forward
    rw [e]
    exact forward.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, hn, rfl⟩))
  exact h hF

/-- A state of the forward whole that is never nonzero together with its turn by `u` is zero. -/
theorem zero_of_turn {ψ : State → ℂ} (h : MemLp ψ 2 haar) (hf : h.toLp ∈ forward) (u : State)
    (h0 : ∀ θ, ψ θ * ψ (u + θ) = 0) : ψ =ᵐ[haar] 0 := by
  have hp : ∀ᵐ θ ∂haar, (h.toLp : Lp ℂ 2 haar) θ * (turned u h.toLp : Lp ℂ 2 haar) θ = 0 := by
    rw [turned_toLp]
    filter_upwards [h.coeFn_toLp, (h.comp_measurePreserving (measurePreserving_add_left haar u)).coeFn_toLp] with θ h1 h2
    rw [h1, h2]
    exact h0 θ
  have hz : (h.toLp : Lp ℂ 2 haar) = 0 := by
    rcases no_zero_product hf (turned_forward u hf) hp with h1 | h1
    · exact h1
    · rw [← norm_eq_zero, ← (turned u).norm_map, h1, norm_zero]
  exact (MemLp.toLp_eq_toLp_iff h MemLp.zero).1 (hz.trans (MemLp.toLp_zero _).symm)

variable {d N : ℕ} [NeZero N] {p q : Fin d → Nat.Primes} {ψ : State → ℂ}

/-- **THEOREM** (never perfect). A state of the forward whole that is inside a telling set is zero. -/
theorem never (hN : 2 ≤ N) (hd : 0 < d) {W : Set State} (tells : Tells N p W) (h : MemLp ψ 2 haar) (hf : h.toLp ∈ forward)
    (al : ∀ θ, ψ θ ≠ 0 → θ ∈ W) : ψ =ᵐ[haar] 0 := by
  have : Fact (1 < N) := ⟨hN⟩
  have z : shift N p 0 = 0 := by
    funext r
    by_cases h : ∃ X, p X = r <;> simp [shift, turn, extend_def, h]
  refine zero_of_turn h hf (shift N p fun _ => 1) fun θ => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have := tells θ 0 (fun _ => 1) (by rw [z, zero_add]; exact al _ h1) (al _ h2)
  exact zero_ne_one (congrFun this ⟨0, hd⟩)

/-- Holders at their first step are told apart, so `never` holds for ready holders too. -/
theorem ready_tells (hq : Injective q) : Tells N q {θ | read N q θ = 0} := fun θ a b ha hb => by
  rw [Set.mem_ofPred_eq, read_shift hq] at ha hb
  exact add_right_cancel (ha.trans hb.symm)

/-! ## As near as we like -/

/-- A state with every level raised by the factor `m`. -/
def raised (m : ℕ) (ψ : State → ℂ) : State → ℂ := fun θ => level m θ * ψ θ

/-- Raising does not change the weights. -/
theorem normSq_raised (m : ℕ) (ψ : State → ℂ) (θ : State) : Complex.normSq (raised m ψ θ) = Complex.normSq (ψ θ) := by
  have h := level_norm m θ
  rw [Complex.mul_conj] at h
  rw [raised, map_mul, show Complex.normSq (level m θ) = 1 by exact_mod_cast h, one_mul]

/-- The continuous states made of finitely many levels. -/
def finite : Submodule ℂ C(State, ℂ) := Submodule.span ℂ (level '' {n | n ≠ 0})

theorem level_mem {n : ℕ} (hn : n ≠ 0) : level n ∈ finite := Submodule.subset_span ⟨n, hn, rfl⟩

theorem level_one : level 1 = 1 := by
  ext θ
  rw [level_apply]
  exact Finset.prod_eq_one fun p hp => by simp [mem_primesOf] at hp

theorem finite_mul {f g : C(State, ℂ)} (hf : f ∈ finite) (hg : g ∈ finite) : f * g ∈ finite := by
  have h := Submodule.mul_mem_mul hf hg
  rw [finite, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  have : level a * level b = level (a * b) := ContinuousMap.ext fun θ => (level_mul ha hb θ).symm
  change level a * level b ∈ finite
  rw [this]
  exact level_mem (mul_ne_zero ha hb)

/-- A continuous state that some rise makes a finite sum of levels. -/
def Rises (f : C(State, ℂ)) : Prop := ∃ m ≠ 0, level m * f ∈ finite

theorem Rises.mul {f g : C(State, ℂ)} : Rises f → Rises g → Rises (f * g) := fun ⟨m, hm, hf⟩ ⟨n, hn, hg⟩ => by
  refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
  have : level (m * n) * (f * g) = level m * f * (level n * g) := by
    ext θ
    simp only [ContinuousMap.mul_apply, level_mul hm hn]
    ring
  rw [this]
  exact finite_mul hf hg

theorem Rises.add {f g : C(State, ℂ)} : Rises f → Rises g → Rises (f + g) := fun ⟨m, hm, hf⟩ ⟨n, hn, hg⟩ => by
  refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
  have : level (m * n) * (f + g) = level n * (level m * f) + level m * (level n * g) := by
    ext θ
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, level_mul hm hn]
    ring
  rw [this]
  exact finite.add_mem (finite_mul (level_mem hn) hf) (finite_mul (level_mem hm) hg)

theorem rises_const (c : ℂ) : Rises (algebraMap ℂ C(State, ℂ) c) := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [level_one, one_mul, Algebra.algebraMap_eq_smul_one, ← level_one]
  exact finite.smul_mem c (level_mem one_ne_zero)

/-- The states that rise, as an algebra. -/
def rising : StarSubalgebra ℂ C(State, ℂ) where
  carrier := {f | Rises f ∧ Rises (star f)}
  mul_mem' h1 h2 := ⟨h1.1.mul h2.1, by rw [star_mul]; exact h2.2.mul h1.2⟩
  add_mem' h1 h2 := ⟨h1.1.add h2.1, by rw [star_add]; exact h1.2.add h2.2⟩
  algebraMap_mem' c := ⟨rises_const c, by rw [← algebraMap_star_comm]; exact rises_const _⟩
  star_mem' h := ⟨h.2, by rw [star_star]; exact h.1⟩

theorem rising_dense : rising.topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun x y hxy => ?_
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hxy
  refine ⟨_, ⟨level p, ⟨⟨1, one_ne_zero, ?_⟩, ⟨p, p.2.ne_zero, ?_⟩⟩, rfl⟩, fun h => hp ?_⟩
  · rw [level_one, one_mul]
    exact level_mem p.2.ne_zero
  · have : level p * star (level p) = level 1 := by
      rw [level_one]
      exact ContinuousMap.ext fun θ => level_norm p θ
    rw [this]
    exact level_mem one_ne_zero
  · change level p x = level p y at h
    rw [level_prime, level_prime, fourier_one, fourier_one] at h
    exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext h)

theorem memLp_raised (m : ℕ) {ψ : State → ℂ} (h : MemLp ψ 2 haar) : MemLp (raised m ψ) 2 haar := by
  refine h.of_le ((level m).continuous.aestronglyMeasurable.mul h.aestronglyMeasurable) (.of_forall fun θ => le_of_eq ?_)
  have := normSq_raised m ψ θ
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- **THEOREM** (as near as we like). Any state, once raised far enough, is within `ε` of the forward whole. -/
theorem forward_near {ψ : State → ℂ} (h : MemLp ψ 2 haar) {ε : ℝ} (hε : 0 < ε) :
    ∃ m ≠ 0, ∃ P ∈ forward, ‖P - (memLp_raised m h).toLp‖ < ε := by
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.1 (ContinuousMap.toLp_denseRange ℂ haar ℂ (p := 2) (by simp)) h.toLp (ε / 2) (half_pos hε)
  have hc : f ∈ closure (rising : Set C(State, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, rising_dense]
    trivial
  set L : C(State, ℂ) →L[ℂ] Lp ℂ 2 haar := ContinuousMap.toLp 2 haar ℂ
  obtain ⟨_, ⟨g, hg, rfl⟩, hgb⟩ := Metric.mem_closure_iff.1
    (image_closure_subset_closure_image L.continuous ⟨f, hc, rfl⟩) (ε / 2) (half_pos hε)
  obtain ⟨m, hm, hP⟩ := hg.1
  have hfin : finite ≤ forward.comap L.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, hn, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  refine ⟨m, hm, L (level m * g), hfin hP, ?_⟩
  have e : ‖L (level m * g) - ((memLp_raised m h).toLp : Lp ℂ 2 haar)‖ = ‖L g - (h.toLp : Lp ℂ 2 haar)‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [Lp.coeFn_sub (L (level m * g)) (memLp_raised m h).toLp, Lp.coeFn_sub (L g) h.toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haar (level m * g), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haar g,
      (memLp_raised m h).coeFn_toLp, h.coeFn_toLp] with θ h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5, h6, ContinuousMap.mul_apply, raised, ← mul_sub, norm_mul]
    have := level_norm m θ
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
    have h7 : ‖level m θ‖ ^ 2 = 1 := by exact_mod_cast this
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h7, one_mul]
  rw [e, ← dist_eq_norm]
  calc dist (L g) h.toLp ≤ dist (L g) (L f) + dist (L f) h.toLp := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_comm]) (by rwa [dist_comm])
    _ = ε := add_halves ε

/-! ## Nearly a record -/

/-- **THEOREM** (the entropy of a record that is not perfect). With at most the weight `ε` outside a telling set, the view holds at most
`d log N`, and falls short of it by what the Born weights `P` do, and `4 ε M ^ 3` more at most. Here `M = N ^ d`. -/
theorem view_entropy (hp : Injective p) {W : Set State} (mW : MeasurableSet W) (tells : Tells N p W) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) {ε : ℝ} (hε : 0 ≤ ε) (out : miss W ψ ≤ ε) :
    d * Real.log N - (((N : ℝ) ^ d * ∑ c, (weights N p ψ h1).prob c ^ 2 - 1) + 4 * ε * ((N : ℝ) ^ d) ^ 3) ≤
        Cut.entropy (Cut.seen_posSemidef (wave N p h)).isHermitian ∧
      Cut.entropy (Cut.seen_posSemidef (wave N p h)).isHermitian ≤ d * Real.log N := by
  have hM := card_pos (N := N) (d := d)
  set M : ℝ := (N : ℝ) ^ d with hMdef
  have cM : (Fintype.card (Fin d → ZMod N) : ℝ) = M := by simp [hMdef]
  have hρ := Cut.seen_posSemidef (wave N p h)
  have tr : ∑ c, (Cut.seen (wave N p h) c c).re = 1 := by
    rw [← (weights N p ψ h1).sum_eq_one]
    exact Finset.sum_congr rfl fun c _ => by rw [show Cut.seen (wave N p h) c c = _ from view_diag hp h h1 c, Complex.ofReal_re]
  have hq : ∀ _ : Fin d → ZMod N, 0 < 1 / M := fun _ => by positivity
  have lo := Cut.shortfall_nonneg (h := hρ.isHermitian) hρ tr hq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cM, mul_one_div_cancel hM.ne'])
  have hi := Cut.shortfall_le (h := hρ.isHermitian) hρ tr hq
  have e : Cut.shortfall hρ.isHermitian (fun _ => 1 / M) = d * Real.log N - Cut.entropy hρ.isHermitian := by
    rw [Cut.shortfall, ← Finset.sum_mul, tr, one_mul, one_div, Real.log_inv, neg_neg, hMdef, Real.log_pow]
  rw [e] at lo hi
  have each : ∀ a, ((Cut.seen (wave N p h) * Cut.seen (wave N p h)) a a).re ≤ (weights N p ψ h1).prob a ^ 2 + 4 * ε * M := fun a => by
    have sq : ((Cut.seen (wave N p h) * Cut.seen (wave N p h)) a a).re = ∑ b, ‖view N p h a b‖ ^ 2 := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hρ.isHermitian.apply b a, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rfl
    have le : ∀ b, ‖view N p h a b‖ ^ 2 ≤ (if a = b then (weights N p ψ h1).prob b ^ 2 else 0) + 4 * ε := fun b => by
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, view_diag hp h h1, Complex.norm_real, Real.norm_of_nonneg ((weights N p ψ h1).nonneg a)]
        linarith
      · have := view_near hp mW tells h h1 out a b
        rw [diagonal_apply_ne _ hab, sub_zero] at this
        rw [ite_eq_right hab, zero_add]
        calc _ ≤ (2 * √ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
          _ = 4 * ε := by rw [mul_pow, Real.sq_sqrt hε]; norm_num
    rw [sq]
    refine (Finset.sum_le_sum fun b _ => le b).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cM]
    ring
  have total : ∑ a, ((Cut.seen (wave N p h) * Cut.seen (wave N p h)) a a).re / (1 / M) ≤
      M * ∑ c, (weights N p ψ h1).prob c ^ 2 + 4 * ε * M ^ 3 := by
    refine (Finset.sum_le_sum fun a _ => div_le_div_of_nonneg_right (each a) (hq 0).le).trans_eq ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cM]
    field_simp
  constructor <;> linarith

theorem integral_normSq_Lp (F : Lp ℂ 2 (haar : Measure State)) : ∫ θ, Complex.normSq (F θ) ∂haar = ‖F‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  change _ = RCLike.re (inner ℂ (F θ) (F θ))
  rw [inner_self_eq_norm_sq]
  beta_reduce
  rw [Complex.normSq_eq_norm_sq]

theorem normSq_le_split (x y : ℂ) {t : ℝ} (ht : 0 < t) :
    Complex.normSq x ≤ (1 + t) * Complex.normSq y + (1 + 1 / t) * Complex.normSq (x - y) := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have tri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have s1 : ‖x‖ ^ 2 ≤ (‖y‖ + ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) tri 2
  have s2 : (1 + t) * ‖y‖ ^ 2 + (1 + 1 / t) * ‖x - y‖ ^ 2 - (‖y‖ + ‖x - y‖) ^ 2 = (t * ‖y‖ - ‖x - y‖) ^ 2 / t := by
    field_simp
    ring
  have s3 : 0 ≤ (t * ‖y‖ - ‖x - y‖) ^ 2 / t := by positivity
  linarith

/-- **THEOREM** (a forward-only state as near a full record as we like). For every `δ > 0` there is a normalised state of the forward
whole whose view has every entry within `δ` of the record, and entropy within `δ` of `d log N`. -/
theorem forward_record (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ψ : State → ℂ) (h : MemLp ψ 2 haar) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1), h.toLp ∈ forward ∧
      (∀ a b, ‖view N p h a b - diagonal (fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ)) a b‖ ≤ δ) ∧
      d * Real.log N - δ ≤ Cut.entropy (Cut.seen_posSemidef (wave N p h)).isHermitian ∧
      Cut.entropy (Cut.seen_posSemidef (wave N p h)).isHermitian ≤ d * Real.log N := by
  set M : ℝ := (N : ℝ) ^ d with hMdef
  have hM : 0 < M := card_pos
  set K : ℝ := 2 + 2 * M + 4 * M ^ 3 with hK
  have hK0 : 0 < K := by positivity
  set η : ℝ := min 1 (δ / K) with hηdef
  have hη : 0 < η := lt_min one_pos (div_pos hδ hK0)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηK : η * K ≤ δ := (le_div_iff₀ hK0).1 (min_le_right _ _)
  -- the record made from ready holders, raised into the forward whole
  have hs : MemLp (after p q (blank N q)) 2 haar := memLp_after hpq memLp_blank
  obtain ⟨m, -, P, hP, hd⟩ := forward_near hs (half_pos hη)
  set φ : State → ℂ := raised m (after p q (blank N q)) with hφ
  have hφm : MemLp φ 2 haar := memLp_raised m hs
  set Φ : Lp ℂ 2 haar := hφm.toLp with hΦ
  have nφ : ∀ θ, Complex.normSq (φ θ) = Complex.normSq (after p q (blank N q) θ) := normSq_raised m _
  have hΦ1 : ‖Φ‖ = 1 := by
    have e := integral_normSq_Lp Φ
    have su : ∫ θ, Complex.normSq (after p q (blank N q) θ) ∂haar = 1 := after_unit hpq (blank_unit (N := N) hq)
    rw [integral_congr_ae (hφm.coeFn_toLp.mono fun θ hθ => by rw [hθ]), funext nφ, su] at e
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e.symm)
  -- normalise
  have hPΦ : |‖P‖ - 1| ≤ ‖P - Φ‖ := by rw [← hΦ1]; exact abs_norm_sub_norm_le P Φ
  have hP0 : 0 < ‖P‖ := by
    have := (abs_le.1 hPΦ).1
    linarith
  set P' : Lp ℂ 2 haar := ((‖P‖⁻¹ : ℝ) : ℂ) • P with hP'
  have nP' : ‖P'‖ = 1 := by
    rw [hP', norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hP0.le), inv_mul_cancel₀ hP0.ne']
  have dP' : ‖P' - P‖ ≤ ‖P - Φ‖ := by
    have e : P' - P = ((‖P‖⁻¹ - 1 : ℝ) : ℂ) • P := by
      rw [hP', Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos hP0, ← abs_mul, abs_of_pos hP0,
      sub_mul, inv_mul_cancel₀ hP0.ne', one_mul, abs_sub_comm]
    exact hPΦ
  have hr : ‖P' - Φ‖ ≤ η := by
    calc ‖P' - Φ‖ = ‖(P' - P) + (P - Φ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖P' - P‖ + ‖P - Φ‖ := norm_add_le _ _
      _ ≤ η := by linarith
  -- the state
  set ψ : State → ℂ := ⇑P' with hψ
  have h : MemLp ψ 2 haar := Lp.memLp P'
  have h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1 := by rw [integral_normSq_Lp, nP', one_pow]
  have hfw : h.toLp ∈ forward := by
    rw [Lp.toLp_coeFn]
    exact forward.smul_mem _ hP
  -- the difference from the raised start
  have hdiff : MemLp (fun θ => ψ θ - φ θ) 2 haar := h.sub hφm
  have idiff : ∫ θ, Complex.normSq (ψ θ - φ θ) ∂haar ≤ η ^ 2 := by
    have e : ∫ θ, Complex.normSq (ψ θ - φ θ) ∂haar = ‖P' - Φ‖ ^ 2 := by
      rw [← integral_normSq_Lp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub P' Φ, hφm.coeFn_toLp] with θ h2 h3
      rw [h2, Pi.sub_apply, h3]
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  have intd := integrable_normSq hdiff
  have nn : ∀ θ, 0 ≤ Complex.normSq (ψ θ - φ θ) := fun θ => Complex.normSq_nonneg _
  -- little out of alignment
  have al := after_aligned (N := N) (p := p) hq blank_ready
  have out : miss (window N p q 0) ψ ≤ η ^ 2 := by
    have e : miss (window N p q 0) ψ = ∫ θ in (window N p q 0)ᶜ, Complex.normSq (ψ θ - φ θ) ∂haar := by
      refine setIntegral_congr_fun (measurableSet_window p q 0).compl fun θ hθ => ?_
      have : φ θ = 0 := by
        by_contra hne
        have hs0 : after p q (blank N q) θ ≠ 0 := fun h0 => hne (by rw [hφ, raised, h0, mul_zero])
        exact hθ (al θ hs0)
      simp only [this, sub_zero]
    rw [e]
    exact (setIntegral_le_integral intd (.of_forall nn)).trans idiff
  have hε : 0 < η ^ 2 := by positivity
  -- the weights are near uniform
  have w0 : ∀ c, ∫ θ in read N p ⁻¹' {c}, Complex.normSq (after p q (blank N q) θ) ∂haar = 1 / M := fun c => by
    have := congrArg (fun P : ProbDist (Fin d → ZMod N) => P.prob c)
      ((weights_after hpq (blank_unit (N := N) hq)).trans (blank_weights hp hq hpq))
    simpa [weights, share hp] using this
  have wle : ∀ c, (weights N p ψ h1).prob c ≤ (1 + η) / M + η + η ^ 2 := fun c => by
    change ∫ θ in read N p ⁻¹' {c}, Complex.normSq (ψ θ) ∂haar ≤ _
    have i1 : IntegrableOn (fun θ => (1 + η) * Complex.normSq (φ θ)) (read N p ⁻¹' {c}) haar :=
      ((integrable_normSq hφm).const_mul _).integrableOn
    have i2 : IntegrableOn (fun θ => (1 + 1 / η) * Complex.normSq (ψ θ - φ θ)) (read N p ⁻¹' {c}) haar :=
      (intd.const_mul _).integrableOn
    calc _ ≤ ∫ θ in read N p ⁻¹' {c}, ((1 + η) * Complex.normSq (φ θ) + (1 + 1 / η) * Complex.normSq (ψ θ - φ θ)) ∂haar :=
          setIntegral_mono (integrable_normSq h).integrableOn (i1.add i2) fun θ => normSq_le_split _ _ hη
      _ = (1 + η) * (1 / M) + (1 + 1 / η) * ∫ θ in read N p ⁻¹' {c}, Complex.normSq (ψ θ - φ θ) ∂haar := by
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul, funext nφ, w0]
      _ ≤ (1 + η) * (1 / M) + (1 + 1 / η) * η ^ 2 := by
          gcongr
          exact (setIntegral_le_integral intd (.of_forall nn)).trans idiff
      _ = (1 + η) / M + η + η ^ 2 := by field_simp; ring
  have sq : ∑ c, (weights N p ψ h1).prob c ^ 2 ≤ (1 + η) / M + η + η ^ 2 := by
    calc _ ≤ ∑ c, (weights N p ψ h1).prob c * ((1 + η) / M + η + η ^ 2) :=
          Finset.sum_le_sum fun c _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (wle c) ((weights N p ψ h1).nonneg c)
      _ = _ := by rw [← Finset.sum_mul, (weights N p ψ h1).sum_eq_one, one_mul]
  obtain ⟨lo, hi⟩ := view_entropy hp (measurableSet_window p q 0) (window_tells hp hpq 0) h h1 hε.le out
  refine ⟨ψ, h, h1, hfw, fun a b => ?_, ?_, hi⟩
  · have := view_near hp (measurableSet_window p q 0) (window_tells hp hpq 0) h h1 out a b
    rw [Real.sqrt_sq hη.le] at this
    have h2 : 2 * η ≤ η * K := by
      rw [hK]
      nlinarith [pow_pos hM 3]
    linarith
  · -- the entropy is near `d log N`
    set X : ℝ := η + M * η + M * η ^ 2 + 4 * η ^ 2 * M ^ 3 with hX
    have hX0 : 0 ≤ X := by positivity
    have hXδ : X ≤ δ := by
      have : X ≤ η * K := by
        have h2 : η ^ 2 ≤ η := by nlinarith
        rw [hK, hX]
        nlinarith [mul_le_mul_of_nonneg_left h2 hM.le, mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * M ^ 3 by positivity)]
      linarith
    have : M * ∑ c, (weights N p ψ h1).prob c ^ 2 - 1 + 4 * η ^ 2 * M ^ 3 ≤ X := by
      have h2 := mul_le_mul_of_nonneg_left sq hM.le
      have h3 : M * ((1 + η) / M + η + η ^ 2) = 1 + η + M * η + M * η ^ 2 := by field_simp
      linarith
    linarith

end

end DimensionalUnification.ForwardOnly

#print axioms DimensionalUnification.ForwardOnly.parts_are_primes
#print axioms DimensionalUnification.ForwardOnly.no_zero_product
#print axioms DimensionalUnification.ForwardOnly.never
#print axioms DimensionalUnification.ForwardOnly.forward_near
#print axioms DimensionalUnification.ForwardOnly.view_entropy
#print axioms DimensionalUnification.ForwardOnly.forward_record

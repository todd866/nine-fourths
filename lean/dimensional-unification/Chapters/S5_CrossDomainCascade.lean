import Chapters.S4_ReversiblePrograms

/-!
# Chapter 5: Cross-Domain Expand–Collapse Cascades and Local Anchor Networks

An arbitrarily high-dimensional wavepulse passing between physical domains (e.g., QM →
Measurement → Thermo → Geometry) translates distinctions via **collapse to an anchor followed by
controlled reversible expansion**, and spatially localized anchor networks yield differential
proper time and spatially varying Landauer heat floors rather than a single global lockstep tick.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S5

open DimensionalUnification.S0 DimensionalUnification.S2 DimensionalUnification.S3 DimensionalUnification.S4

noncomputable section

/-! ## Section 1: Reversible Expand–Collapse Transducers -/

structure WavepulseStage (W₁ A W₂ : Type*) where
  collapse : W₁ → A
  expand : A → (W₂ ≃ W₂)

namespace WavepulseStage

variable {W₁ A W₂ : Type*}

def emit (S : WavepulseStage W₁ A W₂) (w₁ : W₁) (w₂ : W₂) : W₂ :=
  S.expand (S.collapse w₁) w₂

/-- Controlled reversible bijection implementing one collapse–expand stage. -/
def stageEquiv (S : WavepulseStage W₁ A W₂) : (W₁ × W₂) ≃ (W₁ × W₂) where
  toFun p := (p.1, S.expand (S.collapse p.1) p.2)
  invFun p := (p.1, (S.expand (S.collapse p.1)).symm p.2)
  left_inv p := Prod.ext rfl ((S.expand (S.collapse p.1)).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((S.expand (S.collapse p.1)).apply_symm_apply p.2)

theorem stage_translates_distinctions (S : WavepulseStage W₁ A W₂)
    {w₁ w₁' : W₁} {w₂ : W₂}
    (hne : S.expand (S.collapse w₁) w₂ ≠ S.expand (S.collapse w₁') w₂) :
    S.emit w₁ w₂ ≠ S.emit w₁' w₂ :=
  hne

end WavepulseStage

/-- Four-domain reversible cascade `W₁ → W₂ → W₃ → W₄` as an exact bijection. -/
def pipeline3Equiv {W₁ A₁₂ W₂ A₂₃ W₃ A₃₄ W₄ : Type*}
    (S₁₂ : WavepulseStage W₁ A₁₂ W₂)
    (S₂₃ : WavepulseStage W₂ A₂₃ W₃)
    (S₃₄ : WavepulseStage W₃ A₃₄ W₄) :
    (W₁ × W₂ × W₃ × W₄) ≃ (W₁ × W₂ × W₃ × W₄) where
  toFun p :=
    let w₂' := S₁₂.emit p.1 p.2.1
    let w₃' := S₂₃.emit w₂' p.2.2.1
    let w₄' := S₃₄.emit w₃' p.2.2.2
    (p.1, w₂', w₃', w₄')
  invFun p :=
    let w₁ := p.1
    let w₂' := p.2.1
    let w₃' := p.2.2.1
    let w₄' := p.2.2.2
    let w₄ := (S₃₄.expand (S₃₄.collapse w₃')).symm w₄'
    let w₃ := (S₂₃.expand (S₂₃.collapse w₂')).symm w₃'
    let w₂ := (S₁₂.expand (S₁₂.collapse w₁)).symm w₂'
    (w₁, w₂, w₃, w₄)
  left_inv p := by rcases p with ⟨w₁, w₂, w₃, w₄⟩; simp [WavepulseStage.emit]
  right_inv p := by rcases p with ⟨w₁, w₂', w₃', w₄'⟩; simp [WavepulseStage.emit]

theorem pipeline3_translates_signal {W₁ A₁₂ W₂ A₂₃ W₃ A₃₄ W₄ : Type*}
    (S₁₂ : WavepulseStage W₁ A₁₂ W₂)
    (S₂₃ : WavepulseStage W₂ A₂₃ W₃)
    (S₃₄ : WavepulseStage W₃ A₃₄ W₄)
    {w₁ w₁' : W₁} {w₂ : W₂} {w₃ : W₃} {w₄ : W₄}
    (h₁₂ : S₁₂.emit w₁ w₂ ≠ S₁₂.emit w₁' w₂)
    (h₂₃ : ∀ x y : W₂, x ≠ y → S₂₃.emit x w₃ ≠ S₂₃.emit y w₃)
    (h₃₄ : ∀ x y : W₃, x ≠ y → S₃₄.emit x w₄ ≠ S₃₄.emit y w₄) :
    (pipeline3Equiv S₁₂ S₂₃ S₃₄ (w₁, w₂, w₃, w₄)).2.2.2 ≠
      (pipeline3Equiv S₁₂ S₂₃ S₃₄ (w₁', w₂, w₃, w₄)).2.2.2 :=
  h₃₄ _ _ (h₂₃ _ _ h₁₂)

/-- **Incompatible low-dimensional records do not translate, and a space as large as the joint one translates reversibly.** A space
that produces both records is at least as large as their join (`Thesis.join_le`).

If two low-dimensional record spaces `R₁, R₂` are strictly smaller than the `2^n`-state joint
reality (`|R₁| < 2^n`, `|R₂| < 2^n`) and incompatible (`∃ x₁ x₂, π₁ x₁ = π₁ x₂ ∧ π₂ x₁ ≠ π₂ x₂`),
then:
1. No direct low-dimensional function `τ : R₁ → R₂` translates `π₁` into `π₂`;
2. Both `π₁` and `π₂` necessarily merge distinct underlying states;
3. Any higher-dimensional space `W` with `2^n ≤ |W|` supports a lossless embedding `embed` and
   exact decoder `decode : W → R₂` (`decode (embed x) = π₂ x`), and every `WavepulseStage`
   bijection over `(Fin n → Bool) × W` preserves Shannon entropy (`ΔH = 0`). -/
theorem incompatible_low_dim_needs_higher_dim_translator
    {n : ℕ} {R₁ R₂ W : Type*} [Fintype R₁] [Fintype R₂] [Fintype W]
    (π₁ : (Fin n → Bool) → R₁) (π₂ : (Fin n → Bool) → R₂)
    (hcap₁ : Fintype.card R₁ < 2 ^ n)
    (hcap₂ : Fintype.card R₂ < 2 ^ n)
    (hincompat : ∃ x₁ x₂ : Fin n → Bool, π₁ x₁ = π₁ x₂ ∧ π₂ x₁ ≠ π₂ x₂)
    (hhigh : 2 ^ n ≤ Fintype.card W) :
    (¬ ∃ τ : R₁ → R₂, ∀ x, τ (π₁ x) = π₂ x) ∧
    (∃ a b : Fin n → Bool, a ≠ b ∧ π₁ a = π₁ b) ∧
    (∃ c d : Fin n → Bool, c ≠ d ∧ π₂ c = π₂ d) ∧
    (∃ (embed : (Fin n → Bool) ↪ W) (decode : W → R₂),
      ∀ x, decode (embed x) = π₂ x) ∧
    (∀ (S : WavepulseStage (Fin n → Bool) (Fin n → Bool) W)
       (ρ : ProbDist ((Fin n → Bool) × W)),
       shannonEntropy (ρ.mapEquiv S.stageEquiv) = shannonEntropy ρ) := by
  refine ⟨?_, fixed_dim_direct_map_merges hcap₁ π₁,
    fixed_dim_direct_map_merges hcap₂ π₂, ?_,
    fun S ρ => reversible_bijection_zero_entropy_change S.stageEquiv ρ⟩
  · rintro ⟨τ, hτ⟩
    obtain ⟨x₁, x₂, h1, h2⟩ := hincompat
    exact h2 (by rw [← hτ x₁, ← hτ x₂, h1])
  · let eX := Fintype.equivFin (Fin n → Bool)
    let eW := Fintype.equivFin W
    have hle : Fintype.card (Fin n → Bool) ≤ Fintype.card W := by simpa using hhigh
    let castEmb : Fin (Fintype.card (Fin n → Bool)) ↪ Fin (Fintype.card W) :=
      ⟨Fin.castLE hle, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let embed : (Fin n → Bool) ↪ W :=
      eX.toEmbedding.trans (castEmb.trans eW.symm.toEmbedding)
    classical
    let defaultR₂ : R₂ := π₂ (fun _ => false)
    let decode : W → R₂ := fun w =>
      if h : ∃ x : Fin n → Bool, embed x = w then π₂ (Classical.choose h) else defaultR₂
    refine ⟨embed, decode, fun x => ?_⟩
    have hx : ∃ y : Fin n → Bool, embed y = embed x := ⟨x, rfl⟩
    simp only [decode, hx, ↓reduceDIte]
    have hEq : Classical.choose hx = x := embed.injective (Classical.choose_spec hx)
    rw [hEq]

/-- **Finite higher-dimensional "SA bubble" bridges incompatible low-D crust domains:**
for two incompatible low-dimensional crust record spaces `R₁, R₂` (`|R₁|, |R₂| < 2^m`,
crust width `b < m`), any thermal bath `bath`, and any mediator upkeep fraction `0 < α < 1`:
1. No direct crust-to-crust map `τ : R₁ → R₂` translates `π₁` into `π₂`;
2. Every `k`-bit crust-width bridge (`k ≤ b`) merges states AND pays strictly positive
   mandatory Landauer heat `≥ (m - k) k_B T ln 2 > 0`;
3. A **finite** higher-dimensional mediator, the joint space `W := Fin m → Bool` itself (`b < m`),
   holds both records losslessly (`ΔH = 0` on every `WavepulseStage` bijection) AND strictly
   minimizes `totalBridgeFloor bath m α k` over all `k : ℕ`, a cost in which each active bit is
   given the upkeep `α`;
4. Inflating an active mediator toward `∞` incurs unbounded thermodynamic upkeep. -/
theorem crust_translation_via_finite_sa_bubble
    {bath : ThermalBath} {b m : ℕ} {α : ℝ}
    {R₁ R₂ : Type*} [Fintype R₁] [Fintype R₂]
    (π₁ : (Fin m → Bool) → R₁) (π₂ : (Fin m → Bool) → R₂)
    (hbm : b < m) (hα0 : 0 < α) (hα1 : α < 1)
    (hcap₁ : Fintype.card R₁ < 2 ^ m)
    (hcap₂ : Fintype.card R₂ < 2 ^ m)
    (hincompat : ∃ x₁ x₂ : Fin m → Bool, π₁ x₁ = π₁ x₂ ∧ π₂ x₁ ≠ π₂ x₂) :
    (¬ ∃ τ : R₁ → R₂, ∀ x, τ (π₁ x) = π₂ x) ∧
    (∀ k : ℕ, k ≤ b →
      (∀ enc : (Fin m → Bool) → (Fin k → Bool), ∃ x y, x ≠ y ∧ enc x = enc y) ∧
      (∀ proc : CrossSpaceProcess (Fin m → Bool) (Fin k → Bool) bath,
        proc.initial = uniformBits m →
        0 < ((m - k : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
        ((m - k : ℕ) : ℝ) * (bath.kT * Real.log 2) ≤ proc.heat)) ∧
    (Finite (Fin m → Bool) ∧
      (∃ (embed : (Fin m → Bool) ↪ (Fin m → Bool)) (decode : (Fin m → Bool) → R₂),
        ∀ x, decode (embed x) = π₂ x) ∧
      (∀ (S : WavepulseStage (Fin m → Bool) (Fin m → Bool) (Fin m → Bool))
         (ρ : ProbDist ((Fin m → Bool) × (Fin m → Bool))),
         shannonEntropy (ρ.mapEquiv S.stageEquiv) = shannonEntropy ρ) ∧
      (∀ k : ℕ, k ≠ m → totalBridgeFloor bath m α m < totalBridgeFloor bath m α k)) ∧
    (∀ E_max : ℝ, ∃ k : ℕ, E_max < totalBridgeFloor bath m α k) := by
  have htrans := incompatible_low_dim_needs_higher_dim_translator
    (W := Fin m → Bool) π₁ π₂ hcap₁ hcap₂ hincompat (by simp)
  have hgold := goldilocks_translator_dimension (bath := bath) hbm hα0 hα1
  refine ⟨htrans.1, ?_, ⟨inferInstance, htrans.2.2.2.1, htrans.2.2.2.2, hgold.2.1.2.2.2⟩,
    hgold.2.2.2⟩
  intro k hkb
  have hkm : k < m := lt_of_le_of_lt hkb hbm
  have hcard : Fintype.card (Fin k → Bool) < 2 ^ m := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) hkm
  refine ⟨fun enc => fixed_dim_direct_map_merges hcard enc, fun proc hinit => ?_⟩
  have hpos : 0 < ((m - k : ℕ) : ℝ) * (bath.kT * Real.log 2) :=
    (hgold.1 k hkb).1
  exact ⟨hpos, dimensional_compression_heat_floor hkm.le proc hinit⟩

/-! ## Section 2: Spatially Localized Entangled-Anchor Networks -/

structure LocalAnchorNetwork (Site : Type*) (A W Drive : Site → Type*) where
  machine : ∀ p : Site, EntangledAnchorMachine (A p) (W p) (Drive p)

namespace LocalAnchorNetwork

variable {Site : Type*} {A W Drive : Site → Type*}

abbrev Config (A W : Site → Type*) := ∀ p : Site, A p × W p

def step (N : LocalAnchorNetwork Site A W Drive) (cfg : Config A W) : Config A W :=
  fun p => (N.machine p).jointStep (cfg p)

theorem localNetworkStep_iterate (N : LocalAnchorNetwork Site A W Drive)
    (cfg : Config A W) (p : Site) (t : ℕ) :
    ((N.step)^[t] cfg) p = (N.machine p).stateAt (cfg p) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', EntangledAnchorMachine.stateAt_succ]
    change (N.machine p).jointStep (((N.step)^[t] cfg) p) =
      (N.machine p).jointStep ((N.machine p).stateAt (cfg p) t)
    rw [ih]

def localTickCount (N : LocalAnchorNetwork Site A W Drive) [∀ p, DecidableEq (A p)]
    (cfg : Config A W) (p : Site) (t : ℕ) : ℕ :=
  (N.machine p).tickCount (cfg p) t

def localHeatFloor (N : LocalAnchorNetwork Site A W Drive) [∀ p, DecidableEq (A p)]
    (bath : ThermalBath) (b : ℕ) (cfg : Config A W) (p : Site) (t : ℕ) : ℝ :=
  (N.localTickCount cfg p t : ℝ) * ((b : ℝ) * (bath.kT * Real.log 2))

def dilatedStep (N : LocalAnchorNetwork Site A W Drive) [∀ p, DecidableEq (A p)]
    (s : ∀ p : Site, DilatedState (A p) (W p)) :
    ∀ p : Site, DilatedState (A p) (W p) :=
  fun p => tickDilatedStep (N.machine p) (s p)

theorem dilatedStep_injective (N : LocalAnchorNetwork Site A W Drive) [∀ p, DecidableEq (A p)] :
    Function.Injective N.dilatedStep := by
  intro s₁ s₂ heq
  funext p
  exact tickDilatedStep_injective (N.machine p) (congrFun heq p)

def dilatedWhole (N : LocalAnchorNetwork Site A W Drive) [∀ p, DecidableEq (A p)] :
    InjectiveWhole (∀ p : Site, DilatedState (A p) (W p)) where
  T := N.dilatedStep
  injective := N.dilatedStep_injective

theorem dilatedWhole_hasIntrinsicForwardArrow (N : LocalAnchorNetwork Site A W Drive)
    [∀ p, DecidableEq (A p)] [Nonempty Site] [∀ p, Nonempty (A p)] [∀ p, Nonempty (W p)] :
    N.dilatedWhole.HasIntrinsicForwardArrow := by
  obtain ⟨p₀⟩ := ‹Nonempty Site›
  intro hsurj
  apply tickDilatedWhole_hasIntrinsicForwardArrow (N.machine p₀)
  intro target
  classical
  let base : ∀ p : Site, DilatedState (A p) (W p) :=
    fun p => ([], 0, Classical.arbitrary (A p), Classical.arbitrary (W p))
  let tgt : ∀ p : Site, DilatedState (A p) (W p) :=
    fun p => if h : p = p₀ then h ▸ target else base p
  obtain ⟨s, hs⟩ := hsurj tgt
  refine ⟨s p₀, ?_⟩
  have hp := congrFun hs p₀
  simpa [tgt, dilatedWhole, dilatedStep, tickDilatedWhole] using hp

end LocalAnchorNetwork

/-- **Differential proper time and spatially varying Landauer heat:** two sites at the same
metatime step `t = 1` register `1` vs `0` ticks with strictly different local Landauer heat
floors, while the product tick-dilated network carries an intrinsic forward arrow. -/
theorem local_network_differential_proper_time
    {bath : ThermalBath} {b : ℕ} (hb : 1 ≤ b) :
    let A : Bool → Type := fun _ => Bool
    let W : Bool → Type := fun p => if p then Fin 5 else Fin 3
    let N : LocalAnchorNetwork Bool A W W :=
      { machine := fun p => by
          cases p
          · exact programmableDelayMachine 0
          · exact programmableDelayMachine 2 }
    let cfg : LocalAnchorNetwork.Config A W :=
      fun p => by
        cases p
        · exact (false, (0 : Fin 3))
        · exact (false, (0 : Fin 5))
    N.localTickCount cfg false 1 = 1 ∧
    N.localTickCount cfg true 1 = 0 ∧
    N.localHeatFloor bath b cfg true 1 < N.localHeatFloor bath b cfg false 1 ∧
    N.dilatedWhole.HasIntrinsicForwardArrow := by
  let A : Bool → Type := fun _ => Bool
  let W : Bool → Type := fun p => if p then Fin 5 else Fin 3
  let N : LocalAnchorNetwork Bool A W W :=
    { machine := fun p => by
        cases p
        · exact programmableDelayMachine 0
        · exact programmableDelayMachine 2 }
  let cfg : LocalAnchorNetwork.Config A W :=
    fun p => by
      cases p
      · exact (false, (0 : Fin 3))
      · exact (false, (0 : Fin 5))
  have ht0 : N.localTickCount cfg false 1 = 1 :=
    (programmable_metatime_decoupling 0).2.2.1
  have ht1 : N.localTickCount cfg true 1 = 0 :=
    ((programmable_metatime_decoupling 2).1 1 (by omega)).2
  have hheat : N.localHeatFloor bath b cfg true 1 < N.localHeatFloor bath b cfg false 1 := by
    unfold LocalAnchorNetwork.localHeatFloor
    rw [ht0, ht1]
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]
    exact mul_pos (Nat.cast_pos.mpr hb) (mul_pos bath.hkT (Real.log_pos (by norm_num)))
  have : ∀ p : Bool, Nonempty (A p) := fun _ => ⟨false⟩
  have : ∀ p : Bool, Nonempty (W p) := fun p => by
    cases p
    · exact ⟨(0 : Fin 3)⟩
    · exact ⟨(0 : Fin 5)⟩
  exact ⟨ht0, ht1, hheat, N.dilatedWhole_hasIntrinsicForwardArrow⟩

end

end DimensionalUnification.S5

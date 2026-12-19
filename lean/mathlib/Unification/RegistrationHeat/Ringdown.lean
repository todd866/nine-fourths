import Unification.RegistrationHeat.ArrivalBalance

/-!
# Ringdown: a horizon that has not finished measuring

Premise 18: the spatial portion of spacetime is energy swapped around in a mode of oscillation that
leaves no record; at a horizon the exchange is measured, a dimensional collapse, and the record is an
area. This module builds the reading of a ringing horizon given in `docs/REGISTRATION_HEAT.md` §Q
(the lead's reading, a hypothesis tested here, not the author's statement): near the horizon one
exchange mode still swings reversibly; at each label a part of it is registered at the horizon, a
part leaves as exchange that nothing reads, and the rest swings on.

**§1 The substrate model.** The exchange mode is two sites `a, b` with complex amplitudes; the
swing is the reversible exchange `swing φ` (energy passes from one site to the other and back, angle
`φ = Ω δ` per label step `δ`). At each label the mode couples to a fresh horizon cell and a fresh
outgoing mode, both resonant with it: the cell takes the amplitude `√r`, the outgoing mode `√e`,
the mode keeps `√(1 − r − e)`. THEOREMS: the swing conserves energy and is undone by `swing (−φ)`;
the whole step is an isometry and injective (the whole loses nothing, `step_energy`,
`step_injective`); the normal modes `a ± b` are multiplied by `√s e^{∓iφ}` per label, so after `n`
labels they are `exp(−i ω n δ)` times their start with `ω = ±Ω − iγ`, `γ = −ln s/(2δ)`, exactly,
with no shift of `Ω` (`sym_modeAt_exact`, `anti_modeAt_exact`). The registration and escape rates
`γ_reg = r/(2δ)`, `γ_esc = e/(2δ)` are the halved energy fractions per label; the mode's energy falls
by exactly `2δ(γ_reg + γ_esc)` of itself per label (`modeEnergy_succ`), and
`γ_reg + γ_esc ≤ γ ≤ (γ_reg + γ_esc)/s` (`gamma_bounds`).

**§1b One registering site.** When only the horizon side `a` is registered, an eigenvalue `λ` of
the per-label map satisfies `λ² − (1 + √s) cos φ · λ + √s = 0` (`oneSite_charpoly`). A ringing
(non-real) eigenvalue has `|λ|² = √s`, so the decay is half the two-site rate, and
`2 Re λ = (1 + √s) cos φ`: the swing frequency is shifted (`oneSite_ringing`). Ringing needs
`(1 + √s)² cos² φ < 4√s` (`oneSite_ringing_needs`); a horizon that registers too much per label
does not ring.

**§2 The ledger.** The horizon reads a cell's energy and discards its phase, a non-injective map
(`read_not_injective`); the registered energy, priced per bit, is a `TickCount` and a reversible
`RegistrationHeat` ledger (`horizonLedger`). THEOREMS: energy bookkeeping exact at every label,
initial = registered + escaped + swinging (`bookkeeping`); registered : escaped = `r : e` at every
label (`registered_escaped_ratio`); the settled limits `θ E₀`, `(1 − θ) E₀`, `0` with
`θ = r/(r + e) = γ_reg/(γ_reg + γ_esc)` (`registered_tendsto`, `escaped_tendsto`,
`modeEnergy_tendsto`); the swinging energy summed over all labels is `E₀/(r + e)`
(`swing_hasSum`); the ledger's heat is the registered energy exactly when the price is the
Landauer floor `k_B T ln 2` (`horizon_heat_eq_registered_iff`).

**§3 Pencils, the balance, settling.** `RingdownPencils`: a ringdown on every null pencil, with the
energy reaching the horizon quadratic along null rays. THEOREMS: charged with what does not
escape, the mismatch at label `n` is exactly `θ ×` the energy still swinging (`mismatch_eq`);
charged with all that reached the horizon, it is the swinging plus the escaped
(`mismatch_full_eq`); the mismatch tends to `0` and its sum over labels is finite
(`mismatch_tendsto`, `mismatch_hasSum`); at every finite label it is unbounded along every ray that
rings (`ringing_unbounded`), via `quadratic_bounded_vanish`; the settled gain is `θ ×` the full
charge, so one `θ` rescales and a direction-dependent `θ` admits no constant
(`settled_gain_eq`, `settled_no_constant_of_varying`).

**§4 Ticks.** A record that reads in whole ticks of length `δ` cannot tell `ω` from `ω + 2πm/δ`
(`same_record_iff`): the aliases are spaced by `2π/δ` in the real part and share the imaginary part.
At the Unruh thermal tick `δ = ħ/T_U = 2π/κ` the spacing is `κ` (`alias_spacing_unruh`). The decay
rate in units of the tick rate is `−½ ln s` (`gamma_mul_tick`). The NAMED HYPOTHESIS
`ThermalMonodromy μ` (continued one thermal tick along the measurement axis the mode returns times
`μ`) gives real part `(k_B T/ħ) ln |μ|` and imaginary parts spaced by `κ`; for `μ = −m` they are
`(n + ½) κ` (`monodromy_neg_iff`). `OneQuantumOneCell m` (one quantum of the real part pays one
cell of `m` states at the Landauer floor) gives `|μ| = m`; one-bit cells give `ln 2`, not `ln 3`
(`bit_cell_ne_three`).

**§5 Viscosity.** `ShearRegistration`: the shear-focused area (Raychaudhuri's shear term in the
horizon's Killing label, NAMED) registered at the cell density `σ`, fraction `θ`, at the Landauer
floor at `T_U`. THEOREM: `η/s = θ ħ/(4π k_B)` for every `σ` and `κ` (`eta_over_s`); it is the
membrane value `ħ/(4π k_B)` exactly when `θ = 1` (`eta_over_s_membrane_iff`).
-/

namespace Unification.Ringdown

open Complex Real Filter Topology

noncomputable section

/-! ## §1 The substrate model -/

/-- The exchange mode: two sites with complex amplitudes. -/
@[ext] structure Mode where
  /-- The amplitude at the horizon side. -/
  a : ℂ
  /-- The amplitude at the far side. -/
  b : ℂ

namespace Mode

/-- Energy in units of the mode's quantum: `|a|² + |b|²`. -/
def energy (x : Mode) : ℝ := normSq x.a + normSq x.b

theorem energy_nonneg (x : Mode) : 0 ≤ x.energy :=
  add_nonneg (normSq_nonneg _) (normSq_nonneg _)

/-- Both amplitudes scaled by one real factor. -/
def scale (c : ℝ) (x : Mode) : Mode := ⟨(c : ℂ) * x.a, (c : ℂ) * x.b⟩

theorem energy_scale (c : ℝ) (x : Mode) : (scale c x).energy = c ^ 2 * x.energy := by
  simp only [energy, scale, normSq_mul, normSq_ofReal]; ring

/-- The symmetric normal mode `a + b`. -/
def sym (x : Mode) : ℂ := x.a + x.b

/-- The antisymmetric normal mode `a − b`. -/
def anti (x : Mode) : ℂ := x.a - x.b

end Mode

open Mode

/-- **The reversible swing.** Energy passes between the two sites: by angle `φ`,
`a ↦ cos φ · a − i sin φ · b`, `b ↦ −i sin φ · a + cos φ · b`. -/
def swing (φ : ℝ) (x : Mode) : Mode :=
  ⟨(Real.cos φ : ℂ) * x.a - I * (Real.sin φ : ℂ) * x.b,
   -(I * (Real.sin φ : ℂ)) * x.a + (Real.cos φ : ℂ) * x.b⟩

/-- **THEOREM**. The swing conserves the mode's energy. -/
theorem energy_swing (φ : ℝ) (x : Mode) : (swing φ x).energy = x.energy := by
  have h := Real.sin_sq_add_cos_sq φ
  simp only [energy, swing, normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im, neg_re,
    neg_im, I_re, I_im, ofReal_re, ofReal_im]
  linear_combination (x.a.re ^ 2 + x.a.im ^ 2 + x.b.re ^ 2 + x.b.im ^ 2) * h

/-- **THEOREM**. The swing is undone by the swing back: it is reversible. -/
theorem swing_neg_swing (φ : ℝ) (x : Mode) : swing (-φ) (swing φ x) = x := by
  have h : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  ext <;> simp only [swing, Real.cos_neg, Real.sin_neg, ofReal_neg]
  · linear_combination x.a * h - (Real.sin φ : ℂ) ^ 2 * x.a * I_sq
  · linear_combination x.b * h - (Real.sin φ : ℂ) ^ 2 * x.b * I_sq

theorem swing_injective (φ : ℝ) : Function.Injective (swing φ) := fun x y h => by
  rw [← swing_neg_swing φ x, ← swing_neg_swing φ y, h]

theorem exp_neg_mul_I (φ : ℝ) :
    cexp (-(φ * I)) = (Real.cos φ : ℂ) - I * (Real.sin φ : ℂ) := by
  rw [show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
  rw [← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring

theorem exp_mul_I' (φ : ℝ) :
    cexp (φ * I) = (Real.cos φ : ℂ) + I * (Real.sin φ : ℂ) := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]; ring

/-- **THEOREM**. The swing multiplies the symmetric normal mode by `e^{−iφ}`. -/
theorem sym_swing (φ : ℝ) (x : Mode) : sym (swing φ x) = cexp (-(φ * I)) * sym x := by
  rw [exp_neg_mul_I]; simp only [sym, swing]; ring

/-- **THEOREM**. The swing multiplies the antisymmetric normal mode by `e^{iφ}`. -/
theorem anti_swing (φ : ℝ) (x : Mode) : anti (swing φ x) = cexp (φ * I) * anti x := by
  rw [exp_mul_I']; simp only [anti, swing]; ring

theorem sym_scale (c : ℝ) (x : Mode) : sym (scale c x) = c * sym x := by
  simp only [sym, scale]; ring

theorem anti_scale (c : ℝ) (x : Mode) : anti (scale c x) = c * anti x := by
  simp only [anti, scale]; ring

/-- The fraction of the mode that survives one label: `s = 1 − r − e`. -/
def surv (r e : ℝ) : ℝ := 1 - r - e

/-- Admissible fractions: `r, e ≥ 0`, `r + e ≤ 1`. -/
structure Fractions (r e : ℝ) : Prop where
  r_nonneg : 0 ≤ r
  e_nonneg : 0 ≤ e
  le_one : r + e ≤ 1

theorem Fractions.surv_nonneg {r e : ℝ} (h : Fractions r e) : 0 ≤ surv r e := by
  unfold surv; linarith [h.le_one]

/-- **One label of the whole.** The mode swings by `φ`; then the mode keeps `√s` of its
amplitude, a fresh horizon cell (resonant with it) takes `√r`, a fresh outgoing mode `√e`.
The result is (mode, cell, outgoing). -/
def step (φ r e : ℝ) (x : Mode) : Mode × Mode × Mode :=
  (scale (Real.sqrt (surv r e)) (swing φ x), scale (Real.sqrt r) (swing φ x),
    scale (Real.sqrt e) (swing φ x))

/-- **THEOREM** (the whole loses nothing). The energies of the mode, the cell and the outgoing mode
after one label add to the mode's energy before it. -/
theorem step_energy {φ r e : ℝ} (h : Fractions r e) (x : Mode) :
    (step φ r e x).1.energy + (step φ r e x).2.1.energy + (step φ r e x).2.2.energy =
      x.energy := by
  simp only [step, energy_scale, energy_swing]
  rw [Real.sq_sqrt h.surv_nonneg, Real.sq_sqrt h.r_nonneg, Real.sq_sqrt h.e_nonneg]
  unfold surv; ring

/-- **THEOREM** (the whole is reversible). One label of the whole is injective. -/
theorem step_injective {φ r e : ℝ} (h : Fractions r e) : Function.Injective (step φ r e) := by
  intro x y hxy
  apply swing_injective φ
  simp only [step, Prod.mk.injEq] at hxy
  obtain ⟨h1, h2, h3⟩ := hxy
  -- one of the three factors is nonzero, since their squares add to one
  have hsum : Real.sqrt (surv r e) ^ 2 + Real.sqrt r ^ 2 + Real.sqrt e ^ 2 = 1 := by
    rw [Real.sq_sqrt h.surv_nonneg, Real.sq_sqrt h.r_nonneg, Real.sq_sqrt h.e_nonneg, surv]; ring
  have cancel : ∀ c : ℝ, c ≠ 0 → scale c (swing φ x) = scale c (swing φ y) →
      swing φ x = swing φ y := by
    intro c hc hs
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    simp only [scale, Mode.mk.injEq] at hs
    ext
    · exact mul_left_cancel₀ hc' hs.1
    · exact mul_left_cancel₀ hc' hs.2
  by_cases hs : Real.sqrt (surv r e) = 0
  · by_cases hr : Real.sqrt r = 0
    · have he : Real.sqrt e ≠ 0 := by
        intro he; rw [hs, hr, he] at hsum; norm_num at hsum
      exact cancel _ he h3
    · exact cancel _ hr h2
  · exact cancel _ hs h1

/-- The mode after `n` labels. -/
def modeAt (φ r e : ℝ) (x₀ : Mode) : ℕ → Mode
  | 0 => x₀
  | n + 1 => (step φ r e (modeAt φ r e x₀ n)).1

/-- The horizon cell written at label `k`. -/
def cellAt (φ r e : ℝ) (x₀ : Mode) (k : ℕ) : Mode := (step φ r e (modeAt φ r e x₀ k)).2.1

/-- The outgoing mode emitted at label `k`. -/
def outAt (φ r e : ℝ) (x₀ : Mode) (k : ℕ) : Mode := (step φ r e (modeAt φ r e x₀ k)).2.2

/-- **THEOREM**. The mode's energy after `n` labels is `sⁿ E₀`. -/
theorem modeAt_energy {φ r e : ℝ} (h : Fractions r e) (x₀ : Mode) (n : ℕ) :
    (modeAt φ r e x₀ n).energy = surv r e ^ n * x₀.energy := by
  induction n with
  | zero => simp [modeAt]
  | succ n ih =>
    simp only [modeAt, step, energy_scale, energy_swing, Real.sq_sqrt h.surv_nonneg, ih]; ring

theorem cellAt_energy {φ r e : ℝ} (h : Fractions r e) (x₀ : Mode) (k : ℕ) :
    (cellAt φ r e x₀ k).energy = r * (surv r e ^ k * x₀.energy) := by
  simp only [cellAt, step, energy_scale, energy_swing, Real.sq_sqrt h.r_nonneg,
    modeAt_energy h]

theorem outAt_energy {φ r e : ℝ} (h : Fractions r e) (x₀ : Mode) (k : ℕ) :
    (outAt φ r e x₀ k).energy = e * (surv r e ^ k * x₀.energy) := by
  simp only [outAt, step, energy_scale, energy_swing, Real.sq_sqrt h.e_nonneg,
    modeAt_energy h]

/-- **THEOREM** (the normal modes, by label). The symmetric normal mode after `n` labels is
`(√s e^{−iφ})ⁿ` times its start. -/
theorem sym_modeAt (φ r e : ℝ) (x₀ : Mode) (n : ℕ) :
    sym (modeAt φ r e x₀ n) = ((Real.sqrt (surv r e) : ℂ) * cexp (-(φ * I))) ^ n * sym x₀ := by
  induction n with
  | zero => simp [modeAt]
  | succ n ih =>
    simp only [modeAt, step, sym_scale, sym_swing, ih]; ring

theorem anti_modeAt (φ r e : ℝ) (x₀ : Mode) (n : ℕ) :
    anti (modeAt φ r e x₀ n) = ((Real.sqrt (surv r e) : ℂ) * cexp (φ * I)) ^ n * anti x₀ := by
  induction n with
  | zero => simp [modeAt]
  | succ n ih =>
    simp only [modeAt, step, anti_scale, anti_swing, ih]; ring

/-- The decay rate of the amplitude per unit label, `γ = −ln s / (2δ)`. -/
def gamma (r e δ : ℝ) : ℝ := -Real.log (surv r e) / (2 * δ)

/-- The registration rate `r/(2δ)`: half the fraction of the mode's energy registered per label,
per unit label (the amplitude convention). -/
def gammaReg (r δ : ℝ) : ℝ := r / (2 * δ)

/-- The escape rate `e/(2δ)`. -/
def gammaEsc (e δ : ℝ) : ℝ := e / (2 * δ)

theorem sqrt_surv_eq_exp {r e δ : ℝ} (hs : 0 < surv r e) (hδ : 0 < δ) :
    Real.sqrt (surv r e) = Real.exp (-(gamma r e δ * δ)) := by
  have hδ' := hδ.ne'
  have : -(gamma r e δ * δ) = Real.log (surv r e) / 2 := by unfold gamma; field_simp
  rw [this]
  rw [Real.sqrt_eq_iff_mul_self_eq hs.le (Real.exp_pos _).le, ← Real.exp_add]
  rw [show Real.log (surv r e) / 2 + Real.log (surv r e) / 2 = Real.log (surv r e) by ring,
    Real.exp_log hs]

/-- **THEOREM** (the complex rate, exactly). With `s > 0`, label step `δ > 0` and `φ = Ω δ`, the
symmetric normal mode after `n` labels is `exp(−i ω n δ)` times its start, with
`ω = Ω − i γ`, `γ = −ln s/(2δ)`. The swing frequency is not shifted. -/
theorem sym_modeAt_exact {Ω r e δ : ℝ} (hs : 0 < surv r e) (hδ : 0 < δ) (x₀ : Mode) (n : ℕ) :
    sym (modeAt (Ω * δ) r e x₀ n) =
      cexp (-(I * ((Ω : ℂ) - gamma r e δ * I) * ((n : ℂ) * δ))) * sym x₀ := by
  rw [sym_modeAt, sqrt_surv_eq_exp hs hδ, ofReal_exp, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  linear_combination (-(n : ℂ) * (gamma r e δ : ℂ) * δ) * I_sq

/-- **THEOREM**. The antisymmetric normal mode has `ω = −Ω − iγ`. -/
theorem anti_modeAt_exact {Ω r e δ : ℝ} (hs : 0 < surv r e) (hδ : 0 < δ) (x₀ : Mode) (n : ℕ) :
    anti (modeAt (Ω * δ) r e x₀ n) =
      cexp (-(I * (-(Ω : ℂ) - gamma r e δ * I) * ((n : ℂ) * δ))) * anti x₀ := by
  rw [anti_modeAt, sqrt_surv_eq_exp hs hδ, ofReal_exp, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  linear_combination (-(n : ℂ) * (gamma r e δ : ℂ) * δ) * I_sq

/-- **THEOREM** (the rates add exactly in the energy per label). The mode's energy falls in one
label by exactly `2δ (γ_reg + γ_esc)` of itself. -/
theorem modeEnergy_succ {φ r e δ : ℝ} (h : Fractions r e) (hδ : 0 < δ) (x₀ : Mode) (n : ℕ) :
    (modeAt φ r e x₀ (n + 1)).energy =
      (1 - 2 * δ * (gammaReg r δ + gammaEsc e δ)) * (modeAt φ r e x₀ n).energy := by
  rw [modeAt_energy h, modeAt_energy h, pow_succ]
  unfold gammaReg gammaEsc surv
  have := hδ.ne'
  field_simp
  ring

/-- **THEOREM** (the log rate against the sum). `γ_reg + γ_esc ≤ γ ≤ (γ_reg + γ_esc)/s`. So
`γ → γ_reg + γ_esc` as the fraction lost per label goes to zero, and they differ by the factor
`1/s` at most. -/
theorem gamma_bounds {r e δ : ℝ} (hs : 0 < surv r e) (hδ : 0 < δ) :
    gammaReg r δ + gammaEsc e δ ≤ gamma r e δ ∧
      gamma r e δ ≤ (gammaReg r δ + gammaEsc e δ) / surv r e := by
  have h2δ : 0 < 2 * δ := by linarith
  have hsum : gammaReg r δ + gammaEsc e δ = (1 - surv r e) / (2 * δ) := by
    unfold gammaReg gammaEsc surv; field_simp; ring
  rw [hsum]
  unfold gamma
  constructor
  · apply div_le_div_of_nonneg_right _ h2δ.le
    have := Real.log_le_sub_one_of_pos hs
    linarith
  · rw [div_div, div_le_div_iff₀ h2δ (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [Real.log_inv] at h1
    have h3 : -Real.log (surv r e) * surv r e ≤ (surv r e)⁻¹ * surv r e - surv r e := by
      have := mul_le_mul_of_nonneg_right h1 hs.le
      linarith
    rw [inv_mul_cancel₀ hs.ne'] at h3
    nlinarith

/-- **THEOREM** (the extent of measurement). `γ_reg/(γ_reg + γ_esc) = r/(r + e)`. -/
theorem extent_eq {r e δ : ℝ} (hδ : 0 < δ) (hre : 0 < r + e) :
    gammaReg r δ / (gammaReg r δ + gammaEsc e δ) = r / (r + e) := by
  unfold gammaReg gammaEsc
  have := hδ.ne'; have := hre.ne'
  field_simp

/-! ## §1b One registering site -/

/-- One label when only the horizon side `a` is registered (and leaks): the swing, then `a` keeps
`q = √s` of its amplitude. -/
def oneSite (φ q : ℝ) (x : Mode) : Mode := ⟨(q : ℂ) * (swing φ x).a, (swing φ x).b⟩

/-- **THEOREM** (the characteristic equation). Every eigenvalue `λ` of the one-site map
(`oneSite φ q v = λ v` for some `v ≠ 0`) satisfies `λ² − (1 + q) cos φ · λ + q = 0`. -/
theorem oneSite_charpoly {φ q : ℝ} {lam : ℂ} {v : Mode} (hv : v.a ≠ 0 ∨ v.b ≠ 0)
    (hev : oneSite φ q v = ⟨lam * v.a, lam * v.b⟩) :
    lam ^ 2 - (1 + q) * Real.cos φ * lam + q = 0 := by
  simp only [oneSite, swing, Mode.mk.injEq] at hev
  obtain ⟨e1, e2⟩ := hev
  have hc : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  set D := lam ^ 2 - (1 + q) * Real.cos φ * lam + q with hD
  have hDa : D * v.a = 0 := by
    rw [hD]
    linear_combination (-(lam - Real.cos φ)) * e1 + (I * q * Real.sin φ) * e2
      - (q * v.a) * hc + (q * (Real.sin φ) ^ 2 * v.a) * I_sq
  have hDb : D * v.b = 0 := by
    rw [hD]
    linear_combination (-(lam - q * Real.cos φ)) * e2 + (I * Real.sin φ) * e1
      - (q * v.b) * hc + (q * (Real.sin φ) ^ 2 * v.b) * I_sq
  rcases hv with ha | hb
  · exact (mul_eq_zero.1 hDa).resolve_right ha
  · exact (mul_eq_zero.1 hDb).resolve_right hb

/-- A non-real root of a real quadratic `z² − t z + p` has `|z|² = p` and `2 Re z = t`. -/
theorem nonreal_root {t p : ℝ} {z : ℂ} (hz : z ^ 2 - t * z + p = 0) (him : z.im ≠ 0) :
    normSq z = p ∧ 2 * z.re = t := by
  have hre := congrArg Complex.re hz
  have himp := congrArg Complex.im hz
  simp only [sq, sub_re, add_re, mul_re, ofReal_re, ofReal_im, sub_im, add_im, mul_im,
    zero_re, zero_im] at hre himp
  have h2 : 2 * z.re = t := by
    have : z.im * (2 * z.re - t) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left him
    linarith
  refine ⟨?_, h2⟩
  rw [normSq_apply]
  have ht : t = 2 * z.re := h2.symm
  subst ht
  nlinarith

/-- **THEOREM** (one registering site: decay halved, frequency shifted). A ringing eigenvalue
(non-real) of the one-site map with `q = √s` has `|λ|² = √s` and `2 Re λ = (1 + √s) cos φ`. So
each ringing normal mode decays at half the two-site rate, and its swing angle `φ'`
(`λ = |λ| e^{−iφ'}`) satisfies `cos φ' = (1 + √s) cos φ / (2 s^{1/4})`. -/
theorem oneSite_ringing {φ q : ℝ} {lam : ℂ} {v : Mode} (hv : v.a ≠ 0 ∨ v.b ≠ 0)
    (hev : oneSite φ q v = ⟨lam * v.a, lam * v.b⟩) (him : lam.im ≠ 0) :
    normSq lam = q ∧ 2 * lam.re = (1 + q) * Real.cos φ := by
  have h := oneSite_charpoly hv hev
  have h' : lam ^ 2 - (((1 + q) * Real.cos φ : ℝ) : ℂ) * lam + (q : ℂ) = 0 := by
    push_cast; rw [← ofReal_cos]; exact h
  exact nonreal_root h' him

/-- **THEOREM** (a horizon that registers too much does not ring). A ringing eigenvalue requires
`(1 + q)² cos² φ < 4 q`. -/
theorem oneSite_ringing_needs {φ q : ℝ} {lam : ℂ} {v : Mode} (hv : v.a ≠ 0 ∨ v.b ≠ 0)
    (hev : oneSite φ q v = ⟨lam * v.a, lam * v.b⟩) (him : lam.im ≠ 0) :
    ((1 + q) * Real.cos φ) ^ 2 < 4 * q := by
  obtain ⟨hn, hr⟩ := oneSite_ringing hv hev him
  rw [← hr, ← hn, normSq_apply]
  have : 0 < lam.im * lam.im := mul_self_pos.2 him
  nlinarith

/-- **THEOREM**. The factor `(1 + q)/(2√q)` is at least one: a ringing mode's swing angle is pulled
toward a multiple of `π`, `|cos φ'| ≥ |cos φ|`. -/
theorem shift_factor_ge_one {q : ℝ} (hq : 0 < q) : 2 * Real.sqrt q ≤ 1 + q := by
  have h := Real.sq_sqrt hq.le
  nlinarith [sq_nonneg (Real.sqrt q - 1)]

/-! ## §2 The ledger: registered, escaped, swinging -/

/-- The horizon's read of a cell: its energy. The phase is discarded. -/
def read (x : Mode) : ℝ := x.energy

/-- **THEOREM** (registration is a dimensional collapse). The read is not injective: two cells of
opposite phase give the same record. -/
theorem read_not_injective : ¬ Function.Injective read := by
  intro h
  have h1 := @h ⟨1, 0⟩ ⟨-1, 0⟩ (by simp [read, energy])
  have h2 := congrArg Mode.a h1
  norm_num at h2

/-- The energy registered at the horizon up to label `n`: the cells written at labels `< n`. -/
def registered (φ r e : ℝ) (x₀ : Mode) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (cellAt φ r e x₀ k).energy

/-- The energy escaped unread up to label `n`. -/
def escaped (φ r e : ℝ) (x₀ : Mode) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (outAt φ r e x₀ k).energy

variable {φ r e : ℝ}

/-- **THEOREM** (energy bookkeeping, exact at every label). Initial energy = registered + escaped +
still swinging. -/
theorem bookkeeping (h : Fractions r e) (x₀ : Mode) (n : ℕ) :
    x₀.energy = registered φ r e x₀ n + escaped φ r e x₀ n + (modeAt φ r e x₀ n).energy := by
  induction n with
  | zero => simp [registered, escaped, modeAt]
  | succ n ih =>
    have hs := step_energy (φ := φ) h (modeAt φ r e x₀ n)
    simp only [registered, escaped, Finset.sum_range_succ, cellAt, outAt, modeAt] at ih hs ⊢
    linarith

theorem registered_eq (h : Fractions r e) (x₀ : Mode) (n : ℕ) :
    registered φ r e x₀ n = r * (∑ k ∈ Finset.range n, surv r e ^ k) * x₀.energy := by
  simp only [registered, cellAt_energy h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem escaped_eq (h : Fractions r e) (x₀ : Mode) (n : ℕ) :
    escaped φ r e x₀ n = e * (∑ k ∈ Finset.range n, surv r e ^ k) * x₀.energy := by
  simp only [escaped, outAt_energy h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **THEOREM** (registered : escaped = `r : e` at every label). -/
theorem registered_escaped_ratio (h : Fractions r e) (x₀ : Mode) (n : ℕ) :
    e * registered φ r e x₀ n = r * escaped φ r e x₀ n := by
  rw [registered_eq h, escaped_eq h]; ring

/-- The geometric sum: `(r + e) Σ_{k<n} sᵏ = 1 − sⁿ`. -/
theorem geom_surv (r e : ℝ) (n : ℕ) :
    (r + e) * (∑ k ∈ Finset.range n, surv r e ^ k) = 1 - surv r e ^ n := by
  have := geom_sum_mul (surv r e) n
  unfold surv at this ⊢
  linarith

/-- **THEOREM**. `(r + e) × registered = r × (E₀ − swinging)`. -/
theorem registered_closed (h : Fractions r e) (x₀ : Mode) (n : ℕ) :
    (r + e) * registered φ r e x₀ n = r * (x₀.energy - (modeAt φ r e x₀ n).energy) := by
  rw [registered_eq h, modeAt_energy h]
  have := geom_surv r e n
  linear_combination (r * x₀.energy) * this

theorem surv_lt_one {r e : ℝ} (hre : 0 < r + e) : surv r e < 1 := by unfold surv; linarith

/-- **THEOREM** (the mode settles). With `r + e > 0` the swinging energy tends to zero. -/
theorem modeEnergy_tendsto (h : Fractions r e) (hre : 0 < r + e) (x₀ : Mode) :
    Tendsto (fun n => (modeAt φ r e x₀ n).energy) atTop (𝓝 0) := by
  simp only [modeAt_energy h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.surv_nonneg (surv_lt_one hre)).mul_const
    x₀.energy

/-- **THEOREM** (the settled horizon has registered `θ E₀`, `θ = r/(r + e)`). -/
theorem registered_tendsto (h : Fractions r e) (hre : 0 < r + e) (x₀ : Mode) :
    Tendsto (registered φ r e x₀) atTop (𝓝 (r / (r + e) * x₀.energy)) := by
  have hc : ∀ n, registered φ r e x₀ n =
      r / (r + e) * (x₀.energy - (modeAt φ r e x₀ n).energy) := by
    intro n
    rw [div_mul_eq_mul_div, eq_div_iff hre.ne', ← registered_closed h]; ring
  rw [show registered φ r e x₀ = _ from funext hc]
  simpa using ((modeEnergy_tendsto (φ := φ) h hre x₀).const_sub x₀.energy).const_mul (r / (r + e))

/-- **THEOREM** (the settled horizon has let `(1 − θ) E₀` escape unread). -/
theorem escaped_tendsto (h : Fractions r e) (hre : 0 < r + e) (x₀ : Mode) :
    Tendsto (escaped φ r e x₀) atTop (𝓝 (e / (r + e) * x₀.energy)) := by
  have hc : ∀ n, escaped φ r e x₀ n = x₀.energy - (modeAt φ r e x₀ n).energy -
      registered φ r e x₀ n := fun n => by linarith [bookkeeping (φ := φ) h x₀ n]
  rw [show escaped φ r e x₀ = _ from funext hc]
  have := ((modeEnergy_tendsto (φ := φ) h hre x₀).const_sub x₀.energy).sub
    (registered_tendsto (φ := φ) h hre x₀)
  convert this using 2
  have := hre.ne'
  field_simp
  ring

/-- **THEOREM** (the swinging energy, summed over all labels, is finite): `E₀/(r + e)`. -/
theorem swing_hasSum (h : Fractions r e) (hre : 0 < r + e) (x₀ : Mode) :
    HasSum (fun n => (modeAt φ r e x₀ n).energy) (x₀.energy / (r + e)) := by
  simp only [modeAt_energy h]
  have := (hasSum_geometric_of_lt_one h.surv_nonneg (surv_lt_one hre)).mul_right x₀.energy
  convert this using 1
  unfold surv; rw [show (1 - (1 - r - e)) = r + e by ring]; ring

open RegistrationCore in
/-- The horizon's count: the registered energy in bits at the price `price` per bit. -/
def horizonCount (x₀ : Mode) {price : ℝ} (hp : 0 < price) :
    TickCount ℕ where
  count n := registered φ r e x₀ n / price
  mono := by
    apply monotone_nat_of_le_succ
    intro n
    apply div_le_div_of_nonneg_right _ hp.le
    simp only [registered, Finset.sum_range_succ]
    linarith [(cellAt φ r e x₀ n).energy_nonneg]

open RegistrationCore in
/-- The horizon's reversible ledger at temperature `T`: count `registered/price`, heat
`T · k_B ln 2 ×` the count (`RegistrationHeat.ofCount`). -/
def horizonLedger (x₀ : Mode) {price kB T ħ : ℝ} (hp : 0 < price)
    (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) : RegistrationHeat ℕ :=
  RegistrationHeat.ofCount (horizonCount (φ := φ) (r := r) (e := e) x₀ hp) hk hT hħ

open RegistrationCore in
/-- **THEOREM** (the heat the horizon exports). Up to label `n` it is
`k_B T ln 2 × registered / price`; it equals the registered energy exactly when the price per bit is
the Landauer floor `k_B T ln 2` (for `registered ≠ 0`). The escaped energy carries no count and no
heat. -/
theorem horizon_heat_eq_registered_iff (x₀ : Mode) {price kB T ħ : ℝ}
    (hp : 0 < price) (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) (n : ℕ)
    (hreg : registered φ r e x₀ n ≠ 0) :
    (horizonLedger (φ := φ) (r := r) (e := e) x₀ hp hk hT hħ).heat n -
        (horizonLedger (φ := φ) (r := r) (e := e) x₀ hp hk hT hħ).heat 0 = registered φ r e x₀ n ↔
      price = kB * T * Real.log 2 := by
  have h0 : registered φ r e x₀ 0 = 0 := by simp [registered]
  simp only [horizonLedger, RegistrationHeat.ofCount, horizonCount, h0, zero_div, mul_zero,
    sub_zero]
  constructor
  · intro hq
    field_simp at hq
    rw [← hq]; ring
  · intro hq; rw [hq]; field_simp

/-- **THEOREM** (the count advances exactly where amplitude is registered). Between labels `n` and
`n + 1` the registered energy grows by `r sⁿ E₀`: it grows exactly when `r ≠ 0` and the mode still
swings. -/
theorem registered_succ (h : Fractions r e) (x₀ : Mode) (n : ℕ) :
    registered φ r e x₀ (n + 1) - registered φ r e x₀ n =
      r * (modeAt φ r e x₀ n).energy := by
  simp only [registered, Finset.sum_range_succ, cellAt_energy h, modeAt_energy h]; ring

/-! ## §3 Pencils: the balance, and settling -/

open Jacobson in
/-- A ringdown on every null pencil of a local horizon. On the pencil of `k` the energy `E₀ k`
reaches the horizon's exchange mode (quadratic along null rays, as the heat law makes every count,
`LostRegistrars.bits_smul`); the fractions registered and escaped per label are `r k`, `e k`,
constant along each ray. -/
structure RingdownPencils (d : ℕ) where
  /-- The energy that reaches the horizon's exchange on the pencil of `k`. -/
  E₀ : (Fin d → ℝ) → ℝ
  /-- Fraction registered per label. -/
  r : (Fin d → ℝ) → ℝ
  /-- Fraction escaping unread per label. -/
  e : (Fin d → ℝ) → ℝ
  frac : ∀ k, Fractions (r k) (e k)
  E₀_smul : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → E₀ (t • k) = t ^ 2 * E₀ k
  r_smul : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → r (t • k) = r k
  e_smul : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → e (t • k) = e k

namespace RingdownPencils

variable {d : ℕ} (P : RingdownPencils d)

/-- The stored fraction of the pencil, `θ = r/(r + e)`. -/
def theta (k : Fin d → ℝ) : ℝ := P.r k / (P.r k + P.e k)

/-- Energy still swinging after `n` labels. -/
def swingE (n : ℕ) (k : Fin d → ℝ) : ℝ := surv (P.r k) (P.e k) ^ n * P.E₀ k

/-- Energy registered by label `n`. -/
def regE (n : ℕ) (k : Fin d → ℝ) : ℝ :=
  P.r k * (∑ j ∈ Finset.range n, surv (P.r k) (P.e k) ^ j) * P.E₀ k

/-- Energy escaped by label `n`. -/
def escE (n : ℕ) (k : Fin d → ℝ) : ℝ :=
  P.e k * (∑ j ∈ Finset.range n, surv (P.r k) (P.e k) ^ j) * P.E₀ k

/-- **THEOREM**. These are the energies of the substrate model of §1 for any start of energy
`E₀ k`. -/
theorem energies_eq (k : Fin d → ℝ) (φ : ℝ) (x₀ : Mode) (hx : x₀.energy = P.E₀ k) (n : ℕ) :
    P.swingE n k = (modeAt φ (P.r k) (P.e k) x₀ n).energy ∧
      P.regE n k = registered φ (P.r k) (P.e k) x₀ n ∧
      P.escE n k = escaped φ (P.r k) (P.e k) x₀ n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [modeAt_energy (P.frac k), hx]; rfl
  · rw [registered_eq (P.frac k), hx]; rfl
  · rw [escaped_eq (P.frac k), hx]; rfl

/-- The mismatch at label `n` when the matter side is charged with what does not escape, `θ E₀`
(section L: unabsorbed light charges nothing), against what the horizon has registered. -/
def mismatch (n : ℕ) (k : Fin d → ℝ) : ℝ := P.theta k * P.E₀ k - P.regE n k

/-- **THEOREM** (the mismatch is θ × the energy still swinging). -/
theorem mismatch_eq (k : Fin d → ℝ) (hk : 0 < P.r k + P.e k) (n : ℕ) :
    P.mismatch n k = P.theta k * P.swingE n k := by
  unfold mismatch theta regE swingE
  have hg := geom_surv (P.r k) (P.e k) n
  have hne := hk.ne'
  field_simp
  linear_combination (-(P.r k) * P.E₀ k) * hg

/-- **THEOREM** (charged with all that reached the horizon, the mismatch is the swinging plus the
escaped). -/
theorem mismatch_full_eq (k : Fin d → ℝ) (n : ℕ) :
    P.E₀ k - P.regE n k = P.swingE n k + P.escE n k := by
  unfold regE swingE escE
  have hg := geom_surv (P.r k) (P.e k) n
  linear_combination (-(P.E₀ k)) * hg

/-- **THEOREM** (settled: the mismatch tends to zero). -/
theorem mismatch_tendsto (k : Fin d → ℝ) (hk : 0 < P.r k + P.e k) :
    Tendsto (fun n => P.mismatch n k) atTop (𝓝 0) := by
  simp only [P.mismatch_eq k hk, swingE]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (P.frac k).surv_nonneg
    (surv_lt_one hk)).mul_const (P.E₀ k)).const_mul (P.theta k)

/-- **THEOREM** (the mismatch summed over all labels is finite): `θ E₀/(r + e)`. -/
theorem mismatch_hasSum (k : Fin d → ℝ) (hk : 0 < P.r k + P.e k) :
    HasSum (fun n => P.mismatch n k) (P.theta k * P.E₀ k / (P.r k + P.e k)) := by
  simp only [P.mismatch_eq k hk, swingE]
  have := ((hasSum_geometric_of_lt_one (P.frac k).surv_nonneg (surv_lt_one hk)).mul_right
    (P.E₀ k)).mul_left (P.theta k)
  convert this using 1
  unfold surv; rw [show (1 - (1 - P.r k - P.e k)) = P.r k + P.e k by ring]; ring

/-- **THEOREM** (the settled gain is θ × the full charge). -/
theorem settled_gain_eq (k : Fin d → ℝ) (hk : 0 < P.r k + P.e k) :
    Tendsto (fun n => P.regE n k) atTop (𝓝 (P.theta k * P.E₀ k)) := by
  have hc : (fun n => P.regE n k) = fun n => P.theta k * P.E₀ k - P.mismatch n k := by
    funext n; unfold mismatch; ring
  rw [hc]
  simpa using (P.mismatch_tendsto k hk).const_sub (P.theta k * P.E₀ k)

open Jacobson in
/-- **THEOREM** (the mismatch is quadratic along null rays). -/
theorem mismatch_smul (n : ℕ) {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    P.mismatch n (t • k) = t ^ 2 * P.mismatch n k := by
  unfold mismatch theta regE
  rw [P.E₀_smul k hk t ht, P.r_smul k hk t ht, P.e_smul k hk t ht]; ring

open Jacobson in
/-- **THEOREM** (a ringing horizon is not balanced at any finite label, along the ray of a pencil
that rings). If on the null pencil of `k` energy reaches the horizon (`E₀ k ≠ 0`), a part is
registered (`r k > 0`) and a part still swings (`s > 0`), then at every label `n` the mismatch is
unbounded along the ray of `k`. -/
theorem ringing_unbounded (n : ℕ) {k : Fin d → ℝ} (hk : IsNull k) (hE : P.E₀ k ≠ 0)
    (hr : 0 < P.r k) (hs : 0 < surv (P.r k) (P.e k)) :
    ∀ B : ℝ, ∃ t : ℝ, t ≠ 0 ∧ B < |P.mismatch n (t • k)| := by
  intro B
  have hre : 0 < P.r k + P.e k := by linarith [(P.frac k).e_nonneg]
  have hθ : 0 < P.theta k := div_pos hr hre
  have hm : P.mismatch n k ≠ 0 := by
    rw [P.mismatch_eq k hre n, swingE]
    exact mul_ne_zero hθ.ne' (mul_ne_zero (pow_pos hs n).ne' hE)
  set m := |P.mismatch n k| with hm_def
  have hmpos : 0 < m := abs_pos.2 hm
  set t : ℝ := (|B| + 1) / m + 1 with ht_def
  have ht1 : 1 ≤ t := by
    have : 0 ≤ (|B| + 1) / m := div_nonneg (by positivity) hmpos.le
    linarith
  refine ⟨t, by linarith, ?_⟩
  rw [P.mismatch_smul n hk (by linarith), abs_mul, abs_of_nonneg (sq_nonneg t)]
  have htm : (|B| + 1) / m * m = |B| + 1 := div_mul_cancel₀ _ hmpos.ne'
  have h2 : t * m ≤ t ^ 2 * m := by
    apply mul_le_mul_of_nonneg_right _ hmpos.le
    nlinarith
  have h3 : t * m = |B| + 1 + m := by rw [ht_def, add_mul, htm, one_mul]
  linarith [le_abs_self B]

open Jacobson in
/-- **THEOREM** (the same through `quadratic_bounded_vanish`, D¹²). If at label `n` the mismatch were
bounded along every null ray, it would vanish on the cone: so wherever a pencil rings (`E₀ ≠ 0`,
`r > 0`, `s > 0`) the bound fails on some null ray. -/
theorem not_bounded_of_ringing (n : ℕ) {k : Fin d → ℝ} (hk : IsNull k) (hE : P.E₀ k ≠ 0)
    (hr : 0 < P.r k) (hs : 0 < surv (P.r k) (P.e k)) :
    ¬ ∀ k', IsNull k' → ∃ B : ℝ, ∀ t : ℝ, t ≠ 0 → |P.mismatch n (t • k')| ≤ B := by
  intro hB
  have hre : 0 < P.r k + P.e k := by linarith [(P.frac k).e_nonneg]
  have h0 := RegistrationCore.HorizonPencil.quadratic_bounded_vanish (P.mismatch n)
    (fun k' hk' t ht => P.mismatch_smul n hk' ht) hB k hk
  rw [P.mismatch_eq k hre n, swingE] at h0
  exact mul_ne_zero (div_pos hr hre).ne' (mul_ne_zero (pow_pos hs n).ne' hE) h0

/-- **THEOREM** (a stored fraction that depends on the direction admits no constant). If two
pencils that ring have different `θ`, no single constant `c` gives the settled gain as `c ×` the
full charge on both (D⁵'s `no_balance_of_varying`, for the ringdown's `θ`). -/
theorem settled_no_constant_of_varying {k₁ k₂ : Fin d → ℝ} (h₁ : P.E₀ k₁ ≠ 0)
    (h₂ : P.E₀ k₂ ≠ 0) (hne : P.theta k₁ ≠ P.theta k₂) :
    ¬ ∃ c : ℝ, P.theta k₁ * P.E₀ k₁ = c * P.E₀ k₁ ∧ P.theta k₂ * P.E₀ k₂ = c * P.E₀ k₂ := by
  rintro ⟨c, e1, e2⟩
  exact hne ((mul_right_cancel₀ h₁ e1).trans (mul_right_cancel₀ h₂ e2).symm)

/-- **THEOREM** (one `θ` rescales). If every pencil has the same `θ₀ > 0`, the settled gain is
`θ₀ ×` the full charge, so the full charge is the settled gain over `θ₀` (D⁵'s `balance_rescaled`
form, for the ringdown's `θ`). -/
theorem settled_rescaled {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (k : Fin d → ℝ) (hk : 0 < P.r k + P.e k)
    (hθ : P.theta k = θ₀) :
    Tendsto (fun n => P.regE n k / θ₀) atTop (𝓝 (P.E₀ k)) := by
  have := (P.settled_gain_eq k hk).div_const θ₀
  rw [hθ, mul_div_assoc, mul_div_cancel₀ _ hθ₀.ne'] at this
  exact this

end RingdownPencils

end

end Unification.Ringdown

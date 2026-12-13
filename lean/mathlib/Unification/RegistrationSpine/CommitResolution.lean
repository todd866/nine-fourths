import Unification.RegistrationSpine.CommitSymmetry

/-!
# Resolution and dimension

Every fixed finite bank has a positive lower occupation bound uniform
over the initial phases. Across growing banks, retaining a prescribed
opportunity fraction forces better energy resolution relative to gain.
-/
namespace Unification.RegistrationSpine.CommitResolution
open CommitClock PowerTail TimeInfiniteD PrimeBathArrow MeasureTheory Set Filter Real
noncomputable section

theorem fraction_floor {S : Set ℝ} {w L : ℝ} (pw : 0 < w) (pl : 0 < L)
    (cover : ∀ a : ℝ, 0 ≤ a → ∃ t ∈ Ioc a (a+L), Icc (t-w) (t+w) ⊆ S)
    {T : ℝ} (big : 2*L ≤ T) :
    min w (L/2) / L / 2 ≤ occupation S T := by
  have pt : 0 < T := by linarith
  let k := ⌊T/L⌋₊
  have low : (k:ℝ)*L ≤ T := (le_div_iff₀ pl).mp (Nat.floor_le (by positivity))
  have high : T < ((k:ℝ)+1)*L := (div_lt_iff₀ pl).mp (Nat.lt_floor_add_one _)
  have pk : 1 ≤ k := by
    by_contra! h
    have z : k = 0 := by omega
    rw [z,Nat.cast_zero] at high
    linarith
  have p : 0 < (k:ℝ)*L := mul_pos (by exact_mod_cast pk) pl
  have m := (le_div_iff₀ p).mp (block_density_lower_bound pl pw cover pk)
  have e : S ∩ Ioc 0 ((k:ℝ)*L) ⊆ S ∩ Icc 0 T :=
    fun _ h => ⟨h.1,h.2.1.le,h.2.2.trans low⟩
  apply (le_div_iff₀ pt).mpr
  refine le_trans ?_ (m.trans (measureReal_mono e (window T)))
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_min pw.le (by positivity)) pl.le)
  linarith

theorem positive {P : ℕ} (hp : 2 ≤ P) (n : 2 ≤ Nat.primeCounting P) :
    ∃ c > (0:ℝ), ∃ T₀ > (0:ℝ), ∀ θ : PrimeTorus, ∀ T ≥ T₀,
      c ≤ occupation (ready P θ (1/16) (1/16)) T := by
  let w := 1/(64*log P)
  have lw : 0 < log P := log_pos (by exact_mod_cast (show 1 < P by omega))
  have pw : 0 < w := by unfold w; positivity
  obtain ⟨L,pl,h⟩ := paired hp n
  refine ⟨min w (L/2) / L / 2,by positivity,2*L,by positivity,fun θ T ht => ?_⟩
  apply fraction_floor pw pl _ ht
  intro a _
  obtain ⟨i,t,j,low,mid,last,stop,good,_⟩ := h θ a
  change i+w < t at mid
  change t < j-w at last
  change j+w ≤ a+L at stop
  change a < i-w at low
  exact ⟨i,⟨by linarith,by linarith⟩,good⟩

/-- A fixed positive target density forces δ/g to decrease at
least as fast as the reciprocal number of participating modes. -/
theorem resolution {P : ℕ} (n : 0 < Nat.primeCounting P) (θ : PrimeTorus)
    {g δ ρ : ℝ} (pg : 0 < g) (pd : 0 < δ) (pr : 0 < ρ)
    (target : ρ ≤ limsup (occupation (ready P θ g δ)) atTop) :
    δ/g ≤ 16*log (4/ρ) / Nat.primeCounting P := by
  have cap := target.trans (rare n θ pg pd)
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm,← le_div_iff₀ pr] at cap
  have e := (le_log_iff_exp_le (by positivity : 0 < 4/ρ)).mpr cap
  have pn : (0:ℝ) < Nat.primeCounting P := by exact_mod_cast n
  field_simp at e ⊢
  linarith

theorem calibrated_tail {P : ℕ} (n : 0 < Nat.primeCounting P) (θ : PrimeTorus) :
    limsup (occupation (ready P θ (1/16) (1/16))) atTop ≤
      4 * exp (-((Nat.primeCounting P : ℝ)/16)) := by
  exact (rare n θ (g := 1/16) (δ := 1/16) (by norm_num) (by norm_num)).trans
    (le_of_eq (by ring_nf))

end
end Unification.RegistrationSpine.CommitResolution
#print axioms Unification.RegistrationSpine.CommitResolution.fraction_floor
#print axioms Unification.RegistrationSpine.CommitResolution.positive
#print axioms Unification.RegistrationSpine.CommitResolution.resolution
#print axioms Unification.RegistrationSpine.CommitResolution.calibrated_tail

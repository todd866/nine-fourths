import Unification.HilbertHydrodynamics.ClockReadout
import Unification.HilbertHydrodynamics.ClockPower
import Unification.HilbertHydrodynamics.ClockCubePower

/-!
# An exact clock with arbitrarily accurate late imitations

The preparation time is s. All subsequent detector times are denoted t.
For positive restoring frequency and nonnegative damping the initial
near return controls all forward times, simultaneously for every cubic
cutoff. The allowed perturbation is deterministic and uniformly bounded.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Filter Set
open scoped Topology

theorem full_clock_unique (σ : ℝ) (h : 1 < σ)
    {b g ω γ : ℝ} (hb : b ≠ 0) (hg : g ≠ 0)
    {x y : ℝ → Band} {q p v w : ℝ → ℝ} {s r : ℝ}
    (hx : BandSolves b g ω γ x q p) (hy : BandSolves b g ω γ y v w)
    (hs : x 0 = primeBand σ h s) (hr : y 0 = primeBand σ h r)
    {J : Set ℝ} (ho : IsOpen J) (hn : J.Nonempty) (he : EqOn q v J) : s = r := by
  have hm := ((trace_iff hx hy hb hg ho hn).mp he).1
  have ha (j : ℤ) (hj : 2 ≤ j) : primeBand σ h s j = primeBand σ h r j := by
    have eq := congrArg (fun u : Band => u j) hm
    change x 0 j + bandMirror (x 0) j = y 0 j + bandMirror (y 0) j at eq
    simp only [hs, hr, bandMirror_apply, primeBand_left σ h s (2-j) (by omega),
      primeBand_left σ h r (2-j) (by omega), mul_zero, add_zero] at eq
    exact eq
  exact primeBand_identifies σ h (ha 2 (by decide)) (ha 3 (by decide)) (ha 5 (by decide))

theorem approximation_sub (b g ω γ : ℝ) (x y : Band) (n : ℕ) (t : ℝ) :
    approximation b g ω γ (x - y, 0, 0) n t =
      approximation b g ω γ (x, 0, 0) n t - approximation b g ω γ (y, 0, 0) n t := by
  have he : ((x - y, 0, 0) : BandState) = (x,0,0) - (y,0,0) := by simp
  rw [he]
  simp only [approximation, map_sub]

abbrev ClockRecord := (↥(Ici (0 : ℝ)) → ℝ × ℝ × ℝ) ×
  ({n : ℕ // 1 ≤ n} → ↥(Ici (0 : ℝ)) → ℝ)

def futureRecord (b g ω γ : ℝ) (u : Band) : ClockRecord :=
  (fun t => bandObservation b g ω γ t u,
   fun n t => (approximation b g ω γ (u, 0, 0) n t).2.1)

def withinRecord (ε : ℝ) (y z : ClockRecord) : Prop :=
  (∀ t, dist (y.1 t) (z.1 t) < ε) ∧ ∀ n t, |y.2 n t - z.2 n t| < ε

theorem future_control (b g : ℝ) {ω γ ε : ℝ}
    (hw : 0 < ω) (hd : 0 ≤ γ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Band, dist u v < δ →
      withinRecord ε (futureRecord b g ω γ u) (futureRecord b g ω γ v) := by
  obtain ⟨a,ha,fa⟩ := forward_small b g hw hd he
  obtain ⟨c,hc,fc⟩ := cube_small b g hw hd he
  refine ⟨min a c, lt_min ha hc, ?_⟩
  intro u v huv
  rw [dist_eq_norm, lt_min_iff] at huv
  constructor
  · intro t
    change dist (bandObservation b g ω γ t u) (bandObservation b g ω γ t v) < ε
    rw [dist_eq_norm, ← map_sub]
    exact fa _ huv.1 _ t.property
  · intro n t
    have h := fc _ huv.2 _ n.property _ t.property
    rw [approximation_sub] at h
    exact h

theorem later_clock (σ : ℝ) (h : 1 < σ) (b g : ℝ) {ω γ ε : ℝ}
    (hw : 0 < ω) (hd : 0 ≤ γ) (he : 0 < ε) (s L : ℝ) :
    ∃ r : ℝ, L < r ∧ withinRecord ε
      (futureRecord b g ω γ (primeBand σ h s)) (futureRecord b g ω γ (primeBand σ h r)) := by
  obtain ⟨δ,hδ,f⟩ := future_control b g hw hd he
  obtain ⟨τ,hτ,hr⟩ := primeBand_returns σ h
  obtain ⟨n,hn,hdist⟩ := ((hτ.eventually (eventually_gt_atTop (L - s))).and
    ((Metric.tendsto_nhds.mp (hr s)) δ hδ)).exists
  exact ⟨τ n + s, sub_lt_iff_lt_add.mp hn, f _ _ ((dist_comm _ _).trans_lt hdist)⟩

/-- Even a decoder with all future (q,p,x₂) from the limit and q from
every cube n ≥ 1 can have arbitrarily large timing error. The same
reported record can be used at arbitrarily late preparation times. -/
theorem unbounded_clock_error (σ : ℝ) (h : 1 < σ) (b g : ℝ) {ω γ ε : ℝ}
    (hw : 0 < ω) (hd : 0 ≤ γ) (he : 0 < ε) (D : ClockRecord → ℝ) (s R : ℝ) :
    let y := futureRecord b g ω γ (primeBand σ h s)
    ∃ r : ℝ, s < r ∧ R < r ∧ withinRecord ε y (futureRecord b g ω γ (primeBand σ h r)) ∧
      R < |r - D y| := by
  let y := futureRecord b g ω γ (primeBand σ h s)
  obtain ⟨r,hr,close⟩ := later_clock σ h b g hw hd he s (max s (max R (R + D y)))
  rw [max_lt_iff, max_lt_iff] at hr
  exact ⟨r,hr.1,hr.2.1,close,(lt_sub_iff_add_lt.mpr hr.2.2).trans_le (le_abs_self _)⟩

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.full_clock_unique
#print axioms HilbertSpine.ShearSector.approximation_sub
#print axioms HilbertSpine.ShearSector.future_control
#print axioms HilbertSpine.ShearSector.later_clock
#print axioms HilbertSpine.ShearSector.unbounded_clock_error

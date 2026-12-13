import Unification.RegistrationSpine.Composition
import Unification.Chain

/-!
# From finite record tests to a conditional field equation

Only this layer identifies the output labels with a local Lorentz frame.
We keep the supplied geometry and constitutive assumptions explicit.
-/
namespace Unification.RegistrationSpine.HorizonTests
open RecordCone RecordTests Orientation Jacobson Matrix Real
noncomputable section

/-- The existing geometry supplies a symmetric quadratic extension of
the measured imbalance from null generators. -/
def defect (H : HorizonGeometry 4) : Form :=
  (H.κ*H.c) • H.T - (H.TU*H.η*H.c) • H.R

def Balance (H : HorizonGeometry 4) (k : V) : Prop :=
  H.deltaQ k = H.TU * H.η * H.deltaA k

theorem defect_symm (H : HorizonGeometry 4) : (defect H).IsSymm := by
  rw [Matrix.IsSymm,defect,transpose_sub,transpose_smul,transpose_smul,H.T_symm.eq,H.R_symm.eq]

theorem defect_on_null (H : HorizonGeometry 4) (k : V) (hn : IsNull k) :
    Balance H k ↔ quad (defect H) k = 0 := by
  unfold Balance quad defect
  rw [H.heat_flux k hn,H.raychaudhuri_area k hn,sub_mulVec,smul_mulVec,smul_mulVec,
      dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Only equilibrium balance is reduced to nine checks. Geometry,
focusing and the heat flux formula are still supplied on the null cone. -/
theorem nine_iff_clausius (H : HorizonGeometry 4) {t : ℝ} (ht : Resolves t) :
    Nine t (Balance H) ↔ ∀ k, IsNull k → Balance H k := by
  constructor
  · intro h k hn
    have z : Nine t (fun p => quad (defect H) p = 0) :=
      combine (nine_null t) h (fun p hp => (defect_on_null H p hp).mp)
    apply (defect_on_null H k hn).mpr
    have hg : gap k = 0 := by
      have e := hn.1
      rw [form_gap] at e
      exact neg_eq_zero.mp e
    rw [interval_response (defect_symm H) ht z (bracket_values k),
        (bracket_interval (bracket_values k)).2,hg,mul_zero]
  · intro h
    exact transfer (nine_null t) h

/-- A finite list at each point, with possibly different calibrations
at different points. No assumption of a common orientation is needed. -/
theorem nine_iff_einstein {M : Type*} (F : SpacetimeHorizonField M 4)
    (t : M → ℝ) (valid : ∀ x, Resolves (t x)) :
    (∀ x, Nine (t x) (Balance (F.horizon x))) ↔
    (∃ Λ : ℝ, ∀ x, F.R x - ((1/2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix 4 +
      Λ • minkowskiMatrix 4 = (8 * π * newtonG F.ħ F.η) • F.T x) := by
  rw [← clausius_iff_einstein_standard (by decide) F]
  apply forall_congr'
  intro x
  rw [nine_iff_clausius _ (valid x)]
  simp only [Balance,F.horizon_η]

/-- Entry point in the registration units of Chain's third bridge.
At each point all nine inputs are realizable using unsigned comparisons.
The coordinate region, equilibrium pencils and their constitutive
laws remain hypotheses. -/
theorem nine_registration {M : Type*} (s : Geometry.Region M 4) (l : Geometry.Pencils s)
    (u v : M → Axis) (rank : ∀ x, 0 < det (crossRead (u x) (v x))) :
    (∀ x, Nine (tilt (u x) (v x)) (Captured (u x) (v x))) ∧
    ((∀ x, Nine (tilt (u x) (v x)) (fun k =>
        l.deltaQ x k = (Chain.horizonRegistrar l x).minHeat (Chain.horizonBits l x k))) ↔
      (∃ Λ : ℝ, ∀ x, s.R x - ((1/2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix 4 +
        Λ • minkowskiMatrix 4 = (8 * π * newtonG l.ħ l.η) • s.T x)) := by
  refine ⟨fun x => nine_captured _ _ (rank x) _,?_⟩
  have e := nine_iff_einstein l.toHorizonField (fun x => tilt (u x) (v x))
    (fun x => tilt_resolves _ _ (rank x))
  refine Iff.trans ?_ e
  apply forall_congr'
  intro x
  have cost := fun k => Chain.horizon_minHeat_eq_clausius_rhs l x k
    (Chain.horizonRegistrar l x) (Chain.horizonRegistrar_kT l x)
  simp only [cost]
  rfl

/-- A readout on signed differences agrees with the thermodynamic
imbalance only on nonzero single-pulse inputs. No extension to the
interior or to negative intensities is prescribed by the horizon model. -/
def Matches (u v : Axis) (H : HorizonGeometry 4) (f : V → ℝ) : Prop :=
  ∀ k, Captured u v k → k ≠ 0 → f k = H.TU * H.η * H.deltaA k - H.deltaQ k

theorem balance_iff_interval (u v : Axis) (rank : 0 < det (crossRead u v))
    (H : HorizonGeometry 4) {f : V → ℝ} (c : Continuous f) (law : Composition.Pairwise f)
    (link : Matches u v H f) :
    Nine (tilt u v) (Balance H) ↔
      ∀ k lo hi, Brackets k lo hi → f k = f (balanced 1) * (lo * hi) := by
  constructor
  · intro h
    have all : ∀ k, Captured u v k → f k = 0 := by
      intro k hk
      by_cases zero : k = 0
      · subst k
        have e := law 0 0 0
        simp only [add_zero] at e
        linarith
      have hg := ((captured_iff u v rank k).mp hk).2
      have null : IsNull k := ⟨by rw [form_gap,hg,neg_zero],zero⟩
      have bal := (nine_iff_clausius H (tilt_resolves u v rank)).mp h k null
      rw [link k hk zero]
      exact sub_eq_zero.mpr (Eq.symm bal)
    obtain ⟨p,r⟩ := (Composition.thirteen_iff u v rank c law).mpr all
    exact fun _ _ _ b => Composition.from_composition c law (tilt_resolves u v rank) p r b
  · intro h
    refine combine (nine_captured u v rank (tilt u v)) (nine_null (tilt u v)) ?_
    intro k hk hn
    obtain ⟨hi,b⟩ := (bracket_boundary u v rank k).mp hk
    have e := h k 0 hi b
    rw [link k hk hn.2,zero_mul,mul_zero] at e
    exact (sub_eq_zero.mp e).symm

/-- Conditional bridge in both directions. The thermodynamic model fixes
only a boundary value. Continuity and pairwise composition are independently
assumed for the record response on the full space of differences. -/
theorem einstein_iff_record_law {M : Type*} (F : SpacetimeHorizonField M 4)
    (u v : M → Axis) (rank : ∀ x, 0 < det (crossRead (u x) (v x)))
    (f : M → V → ℝ) (c : ∀ x, Continuous (f x)) (law : ∀ x, Composition.Pairwise (f x))
    (link : ∀ x, Matches (u x) (v x) (F.horizon x) (f x)) :
    (∃ Λ : ℝ, ∀ x, F.R x - ((1/2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix 4 +
      Λ • minkowskiMatrix 4 = (8 * π * newtonG F.ħ F.η) • F.T x) ↔
    ∀ x k lo hi, Brackets k lo hi → f x k = f x (balanced 1) * (lo * hi) := by
  refine (nine_iff_einstein F (fun x => tilt (u x) (v x))
    (fun x => tilt_resolves _ _ (rank x))).symm.trans ?_
  exact forall_congr' fun x => balance_iff_interval _ _ (rank x) _ (c x) (law x) (link x)

end
end Unification.RegistrationSpine.HorizonTests
#print axioms Unification.RegistrationSpine.HorizonTests.defect_symm
#print axioms Unification.RegistrationSpine.HorizonTests.defect_on_null
#print axioms Unification.RegistrationSpine.HorizonTests.nine_iff_clausius
#print axioms Unification.RegistrationSpine.HorizonTests.nine_iff_einstein
#print axioms Unification.RegistrationSpine.HorizonTests.nine_registration
#print axioms Unification.RegistrationSpine.HorizonTests.balance_iff_interval
#print axioms Unification.RegistrationSpine.HorizonTests.einstein_iff_record_law

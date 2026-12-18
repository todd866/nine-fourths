import Unification.HilbertHydrodynamics.ClockBeat
import Unification.HilbertHydrodynamics.ClockFuture

/-!
# From the arithmetic Fourier orbit to a reciprocal detector

A signed quadrature prepares the initial fluid band. The same family
feeds a convergent sequence of Galerkin experiments. A sharp spatial
threshold gives exact timing in the chosen model, but even the combined
future records have arbitrarily accurate imitations at unbounded delays.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PhaseCascade Unification.OnsagerFlux
open Unification.PrimeOrbitStates PrimeFlow Filter Set
open scoped ComplexConjugate Topology

variable (σ : ℝ) (h : 1 < σ) (b g ω γ : ℝ)

/-- The initial Fourier coefficients, infinite evolution and all
cubic measurements are those of one preparation. -/
theorem clock_experiment (s : ℝ) :
    let v := approximation b g ω γ (primeBand σ h s, 0, 0)
    ∃ x q p, x 0 = primeBand σ h s ∧ q 0 = 0 ∧ p 0 = 0 ∧
      BandSolves b g ω γ x q p ∧
      (∀ j : ℕ, 1 ≤ j → W b (x 0) (R j) 0 =
        ((-(phase rate s (R j) * conj (phase rate s (R 1)) * prepared σ h j).im : ℝ) : ℂ)) ∧
      (∀ n : ℕ, 1 ≤ n → GlobalGalerkin (triCube (2*n)) g ω γ
        (fun t => bandField (triCube (2*n)) b (v n t).1)
        (fun t => (v n t).2.1) (fun t => (v n t).2.2)) ∧
      (∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn v (fun t => (x t, q t, p t)) atTop (Icc 0 T)) ∧
      (∀ k, iteratedDeriv k q 0 = clockJet σ h b g ω γ s k) := by
  obtain ⟨x,q,p,hx,hq,hp,hd⟩ := band_exists b g ω γ (primeBand σ h s) 0 0
  refine ⟨x,q,p,hx,hq,hp,hd,?_,approximation_galerkin b g ω γ _,?_,
    jet_on_orbit σ h b g ω γ hd hx hq hp⟩
  · rw [hx]
    exact clock_beat_velocity b σ h s
  · intro T hT
    simpa only [hx,hq,hp] using galerkin_limit hd T hT

/-- For a cube of radius 2n and any positive observation horizon, the
position trace identifies the preparation time precisely when n ≥ 5. -/
theorem clock_cutoff_iff (hb : b ≠ 0) (hg : g ≠ 0) (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Function.Injective (fun s : ℝ => fun t : ↥(Ioo 0 T) =>
      (approximation b g ω γ (primeBand σ h s,0,0) n t).2.1) ↔ 5 ≤ n := by
  constructor
  · intro hi
    by_contra hn
    obtain ⟨s,t,_,hlt,_,_,_,he⟩ := low_alias σ h b g ω γ hb hg 0
    apply hlt.ne
    apply hi
    funext u
    exact congrArg (fun f : ℝ → BandState => (f u).2.1) (he n (by omega))
  · intro hn s r eq
    have he := early_jet b g ω γ (primeBand σ h s,0,0) (primeBand σ h r,0,0) n hT
      (fun t ht => congrFun eq ⟨t,ht⟩)
    exact jet_six σ h b g ω γ hb hg (fun k hk => he k (by omega))

/-- Even a single fixed schedule can be exact on the whole real line.
No decoder on the strictly richer joint record has bounded worst-case
timing error at any positive uniform noise level. -/
theorem clock_exact_and_unstable (hb : b ≠ 0) (hg : g ≠ 0) (hw : 0 < ω) (hd : 0 ≤ γ)
    {T : ℝ} (hT : 0 < T) :
    (∃ S : Finset ℝ, S.card ≤ 4 ∧ (∀ t ∈ S, t ∈ Ioo 0 T) ∧
      ∀ s r, (∀ t ∈ S, clockPosition σ h b g ω γ s t = clockPosition σ h b g ω γ r t) →
        s = r) ∧
    (∀ ε : ℝ, 0 < ε → ∀ D : ClockRecord → ℝ, ∀ s R : ℝ,
      let y := futureRecord b g ω γ (primeBand σ h s)
      ∃ r : ℝ, s < r ∧ R < r ∧ withinRecord ε y (futureRecord b g ω γ (primeBand σ h r)) ∧
        R < |r - D y|) := by
  obtain ⟨S,hs,ht,hr⟩ := clock_schedule b g ω γ hb hg hT
  exact ⟨⟨S,hs,ht,(hr σ h).1⟩, fun _ he => unbounded_clock_error σ h b g hw hd he⟩

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.clock_experiment
#print axioms HilbertSpine.ShearSector.clock_cutoff_iff
#print axioms HilbertSpine.ShearSector.clock_exact_and_unstable

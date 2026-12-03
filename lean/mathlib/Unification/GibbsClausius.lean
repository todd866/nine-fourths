import Unification.MixtureKraft
import Unification.WriteFluctuation

/-!
# Clausius for finite Gibbs states

For one fixed energy the entropy produced by relaxing an arbitrary state `p` to the
Gibbs state, with heat equal to the drop in mean energy, is Boltzmann's constant times
the Kullback–Leibler divergence. That divergence is nonnegative.

For a detailed-balance protocol the same inequality is the equilibrium form of the
mean second law. The heat is the mean work minus the equilibrium energy change, and
the entropy production is `(⟨W⟩ - ΔF) / T`.
-/

namespace Unification.GibbsClausius

open Landauer WriteFluctuation MixtureKraft
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {bath : ThermalBath}

/-- Mean energy of a finite distribution. -/
def stateEnergy (p : ProbDist Ω) (E : Ω → ℝ) : ℝ :=
  ∑ ω, p.prob ω * E ω

/-- Kullback–Leibler divergence `∑ p log(p / q)` against a positive weight. -/
def klDiv (p : ProbDist Ω) (q : Ω → ℝ) : ℝ :=
  ∑ ω, p.prob ω * Real.log (p.prob ω / q ω)

private theorem gibbs_prob_pos (E : Ω → ℝ) (x : Ω) : 0 < (gibbs bath E).prob x :=
  div_pos (Real.exp_pos _) (partition_pos bath E)

private theorem log_gibbs (E : Ω → ℝ) (x : Ω) :
    Real.log ((gibbs bath E).prob x) = -E x / bath.kT - Real.log (partition bath E) := by
  unfold gibbs boltzmann
  rw [Real.log_div (Real.exp_pos _).ne' (partition_pos bath E).ne', Real.log_exp]

/-- Shannon entropy of a Gibbs state is the mean energy over `kT` plus `log Z`. -/
theorem shannonEntropy_gibbs (E : Ω → ℝ) :
    shannonEntropy (gibbs bath E) =
      stateEnergy (gibbs bath E) E / bath.kT + Real.log (partition bath E) := by
  rw [shannonEntropy_eq_neg_sum]
  have hpoint (x : Ω) :
      (gibbs bath E).prob x * Real.log ((gibbs bath E).prob x) =
        (gibbs bath E).prob x * (-E x / bath.kT - Real.log (partition bath E)) := by
    rw [log_gibbs]
  simp_rw [hpoint]
  unfold stateEnergy
  calc
    -(∑ x, (gibbs bath E).prob x * (-E x / bath.kT - Real.log (partition bath E))) =
        ∑ x, (gibbs bath E).prob x * (E x / bath.kT) +
          (∑ x, (gibbs bath E).prob x) * Real.log (partition bath E) := by
      rw [← Finset.sum_neg_distrib]
      have hterm (x : Ω) :
          -((gibbs bath E).prob x * (-E x / bath.kT - Real.log (partition bath E))) =
            (gibbs bath E).prob x * (E x / bath.kT) +
              (gibbs bath E).prob x * Real.log (partition bath E) := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ x, (gibbs bath E).prob x * E x) / bath.kT + Real.log (partition bath E) := by
      rw [(gibbs bath E).sum_eq_one, one_mul]
      congr 1
      have hterm (x : Ω) : (gibbs bath E).prob x * (E x / bath.kT) =
          ((gibbs bath E).prob x * E x) / bath.kT := by field_simp [bath.kT_pos.ne']
      rw [Finset.sum_congr rfl fun x _ => hterm x]
      exact (Finset.sum_div Finset.univ (fun x => (gibbs bath E).prob x * E x) bath.kT).symm

theorem klDiv_gibbs (p : ProbDist Ω) (E : Ω → ℝ) :
    klDiv p (gibbs bath E).prob =
      -shannonEntropy p + stateEnergy p E / bath.kT + Real.log (partition bath E) := by
  unfold klDiv
  have hpoint (x : Ω) :
      p.prob x * Real.log (p.prob x / (gibbs bath E).prob x) =
        p.prob x * Real.log (p.prob x) -
          p.prob x * (-E x / bath.kT - Real.log (partition bath E)) := by
    by_cases h0 : p.prob x = 0
    · simp [h0]
    · rw [Real.log_div h0 (gibbs_prob_pos E x).ne', log_gibbs E x]
      ring
  simp_rw [hpoint, Finset.sum_sub_distrib]
  have hS : ∑ x, p.prob x * Real.log (p.prob x) = -shannonEntropy p := by
    rw [shannonEntropy_eq_neg_sum, neg_neg]
  have hU :
      ∑ x, p.prob x * (-E x / bath.kT - Real.log (partition bath E)) =
        -(stateEnergy p E / bath.kT) - Real.log (partition bath E) := by
    unfold stateEnergy
    calc
      _ = ∑ x, (-(p.prob x * E x) / bath.kT -
          p.prob x * Real.log (partition bath E)) := by
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = -(∑ x, p.prob x * E x) / bath.kT -
          (∑ x, p.prob x) * Real.log (partition bath E) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        · rw [← Finset.sum_neg_distrib, ← Finset.sum_div]
        · rw [← Finset.sum_mul]
      _ = _ := by rw [p.sum_eq_one, one_mul, neg_div]
  rw [hS, hU]
  ring

/-- The Gibbs divergence of a positive normalized weight is nonnegative. -/
theorem kl_gibbs_nonneg (p : ProbDist Ω) (E : Ω → ℝ) :
    0 ≤ klDiv p (gibbs bath E).prob := by
  simpa [klDiv] using gibbs_divergence_nonneg p (fun x => gibbs_prob_pos E x)
    (le_of_eq (gibbs bath E).sum_eq_one)

theorem gibbsEntropy_gibbs (E : Ω → ℝ) :
    gibbsEntropy bath.k (gibbs bath E) =
      (stateEnergy (gibbs bath E) E - freeEnergy bath E) / bath.T := by
  set U := stateEnergy (gibbs bath E) E with hU
  set Z := partition bath E with hZ
  clear_value U Z
  have hS := shannonEntropy_gibbs (bath := bath) E
  rw [← hU, ← hZ] at hS
  rw [gibbsEntropy, hS, freeEnergy, ← hZ]
  have hT := bath.hT.ne'
  have hk := bath.hk.ne'
  apply (eq_div_iff hT).2
  unfold ThermalBath.kT
  have hkT : bath.k * bath.T ≠ 0 := mul_ne_zero hk hT
  calc
    bath.k * (U / (bath.k * bath.T) + Real.log Z) * bath.T =
        (bath.k * bath.T) * (U / (bath.k * bath.T)) + bath.k * bath.T * Real.log Z := by ring
    _ = U + bath.k * bath.T * Real.log Z := by
      rw [mul_div_cancel₀ _ hkT]
    _ = U - -(bath.k * bath.T) * Real.log Z := by ring

/-- Relaxing `p` to the Gibbs state at fixed energy produces `k` times the divergence. -/
theorem relaxation_production_eq_kl (p : ProbDist Ω) (E : Ω → ℝ) :
    gibbsEntropy bath.k (gibbs bath E) - gibbsEntropy bath.k p +
      bath.entropyChange (stateEnergy p E - stateEnergy (gibbs bath E) E) =
    bath.k * klDiv p (gibbs bath E).prob := by
  set Uγ := stateEnergy (gibbs bath E) E with hUγ
  set Up := stateEnergy p E with hUp
  set Sγ := shannonEntropy (gibbs bath E) with hSγ
  set Sp := shannonEntropy p with hSp
  set Z := partition bath E with hZ
  clear_value Uγ Up Sγ Sp Z
  have hS : Sγ = Uγ / bath.kT + Real.log Z := by
    simpa [← hSγ, ← hUγ, ← hZ] using shannonEntropy_gibbs (bath := bath) E
  have hkl : klDiv p (gibbs bath E).prob = -Sp + Up / bath.kT + Real.log Z := by
    simpa [← hSp, ← hUp, ← hZ] using klDiv_gibbs (bath := bath) p E
  rw [gibbsEntropy, gibbsEntropy, ← hSγ, ← hSp, hS, hkl]
  unfold ThermalBath.entropyChange ThermalBath.kT
  have hk := bath.hk.ne'
  have hT := bath.hT.ne'
  have hcancel : bath.k * (Uγ / (bath.k * bath.T)) = Uγ / bath.T := by
    field_simp [hk, hT]
  calc
    bath.k * (Uγ / (bath.k * bath.T) + Real.log Z) - bath.k * Sp + (Up - Uγ) / bath.T =
        bath.k * (Uγ / (bath.k * bath.T)) + bath.k * Real.log Z - bath.k * Sp +
          (Up - Uγ) / bath.T := by ring
    _ = Uγ / bath.T + bath.k * Real.log Z - bath.k * Sp + (Up - Uγ) / bath.T := by rw [hcancel]
    _ = bath.k * (-Sp + Up / (bath.k * bath.T) + Real.log Z) := by
      field_simp [hk, hT]
      ring

/-- Gibbs relaxation. Its Clausius field is the divergence inequality. -/
noncomputable def relaxationProcess (E : Ω → ℝ) (p : ProbDist Ω) :
    ThermodynamicProcess (Ω := Ω) bath where
  initial := p
  final := gibbs bath E
  heat := stateEnergy p E - stateEnergy (gibbs bath E) E
  second_law := by
    rw [relaxation_production_eq_kl]
    exact mul_nonneg bath.hk.le (kl_gibbs_nonneg p E)

/-- Heat delivered to the bath by a protocol whose endpoints are the equilibrium states. -/
def equilibriumHeat {n : ℕ} (P : Protocol Ω bath n) : ℝ :=
  P.expect P.work -
    (stateEnergy (gibbs bath (P.energy (Fin.last n))) (P.energy (Fin.last n)) -
      stateEnergy (gibbs bath (P.energy 0)) (P.energy 0))

theorem equilibrium_production {n : ℕ} (P : Protocol Ω bath n) :
    gibbsEntropy bath.k (gibbs bath (P.energy (Fin.last n))) -
        gibbsEntropy bath.k (gibbs bath (P.energy 0)) +
        bath.entropyChange (equilibriumHeat P) =
      (P.expect P.work - P.deltaF) / bath.T := by
  set U1 := stateEnergy (gibbs bath (P.energy (Fin.last n))) (P.energy (Fin.last n)) with hU1def
  set U0 := stateEnergy (gibbs bath (P.energy 0)) (P.energy 0) with hU0def
  set F1 := freeEnergy bath (P.energy (Fin.last n)) with hF1
  set F0 := freeEnergy bath (P.energy 0) with hF0
  clear_value U1 U0 F1 F0
  have h1 : gibbsEntropy bath.k (gibbs bath (P.energy (Fin.last n))) = (U1 - F1) / bath.T := by
    simpa [hU1def, hF1] using gibbsEntropy_gibbs (bath := bath) (P.energy (Fin.last n))
  have h0 : gibbsEntropy bath.k (gibbs bath (P.energy 0)) = (U0 - F0) / bath.T := by
    simpa [hU0def, hF0] using gibbsEntropy_gibbs (bath := bath) (P.energy 0)
  rw [h1, h0]
  unfold equilibriumHeat ThermalBath.entropyChange Protocol.deltaF
  rw [← hU1def, ← hU0def, ← hF1, ← hF0]
  field_simp [bath.hT.ne']
  ring

/-- Equilibrium endpoints of a detailed-balance protocol. The Clausius field is
Jarzynski's equality plus Jensen's inequality. -/
noncomputable def equilibriumProcess {n : ℕ} (P : Protocol Ω bath n) :
    ThermodynamicProcess (Ω := Ω) bath where
  initial := gibbs bath (P.energy 0)
  final := gibbs bath (P.energy (Fin.last n))
  heat := equilibriumHeat P
  second_law := by
    rw [equilibrium_production]
    exact div_nonneg (sub_nonneg.mpr P.second_law_average) bath.hT.le

#print axioms gibbs_prob_pos
#print axioms log_gibbs
#print axioms shannonEntropy_gibbs
#print axioms klDiv_gibbs
#print axioms kl_gibbs_nonneg
#print axioms gibbsEntropy_gibbs
#print axioms relaxation_production_eq_kl
#print axioms equilibrium_production

end

end Unification.GibbsClausius

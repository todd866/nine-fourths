import Unification.OscillatorNavierStokes.Viscosity
import Unification.PrimeBathArrow

/-!
# The viscous arrow is the prime-bath arrow

Give every resolved Fourier mode a bath of prime-rooted oscillators: one oscillator for each prime
`p` of a finite set `s`, at frequency `log p` (`primeWhole`). The memory kernel of the resolved law
is then the cut amplitude of `PrimeBathArrow`, run backwards in time:
`Kₖ(τ) = Σ_{p ∈ s} |cₖ(p)|² e^{-iτ log p} = finiteCutAmp s cₖ (-τ)` (`primeWhole_memoryKernel`).

## What is proved

* `finiteCutAmp_neg`: a finite cut amplitude at `-t` is the conjugate of its value at `t`.
* `primeKernel_returns`: **the memory of a finite prime bath returns.** For every `ε > 0` and every
  `T₀`, some `τ > T₀` has `‖Kₖ(τ) - Kₖ(0)‖ < ε`.
* `primeKernel_not_tendsto_zero`: hence a finite prime bath with any nonzero coupling never forgets:
  its kernel does not tend to `0`. A Markov limit, in which the kernel concentrates at `τ = 0`
  (`MarkovLimit.markov_limit`), is impossible inside any finite prime cut.
* `infinitePrimeKernel_drops`: for the kernel `K∞(τ) = Σ'_p |c(p)|² e^{-iτ log p}` of the infinite
  prime bath, normalised with no dominant prime, `|K∞(0)|² = 1` while the long-time mean of
  `|K∞(τ)|²` is `Σ'_p |c(p)|⁴ < 1`: the memory never coherently returns on average.
* `viscous_arrow`: both statements together with `OrbitSector.simultaneous_return`: the prime whole
  itself returns, along one sequence of times, to every state.

## Reading

The bath energy gained in `Viscosity.bath_gain_eq_viscous_loss` is energy placed in these
oscillators. In a finite prime cut it comes back, because the memory returns; with all primes it
does not come back on average. The arrow of viscous time is the arrow of the prime cut, the same
arrow that `PrimeBathArrow` reads as registration at the cut. That identification is a reading:
the theorems are the statements above.

## What is not proved

The infinite prime bath is not a `Whole` here (a `Whole` has finitely many bath oscillators per
mode), so `K∞` is the kernel such a bath would have, not the kernel of a solved infinite system.
The log-prime frequencies are not dense on any band, so they do not by themselves give the flat
band of `MarkovLimit`; the Markov limit is a separate dense-bath limit.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex Filter Unification.Triads Unification.PrimeBathArrow
open scoped Topology ComplexConjugate

variable {T : Truncation}

/-- The Galerkin whole whose bath for every wavevector is one oscillator per prime `p ∈ s`, at
frequency `log p`, with coupling `c k p`. -/
def primeWhole (T : Truncation) (s : Finset Nat.Primes) (ω : T.K → ℝ) (c : T.K → Nat.Primes → ℂ) :
    Whole (Coord T) s :=
  galerkinWhole T ω (fun _ p => Real.log (p.1.val : ℝ)) (fun k p => c k p.1)

theorem rot_log_eq_primeMode (p : Nat.Primes) (τ : ℝ) :
    rot (Real.log (p.val : ℝ)) τ = primeMode p (-τ) := by
  simp only [rot, primeMode]
  congr 1
  push_cast
  ring

/-- **The memory kernel of a prime bath is the backward cut amplitude.** -/
theorem primeWhole_memoryKernel (s : Finset Nat.Primes) (ω : T.K → ℝ) (c : T.K → Nat.Primes → ℂ)
    (k : T.K) (a : Fin 3) (τ : ℝ) :
    memoryKernel (primeWhole T s ω c) (k, a) τ = finiteCutAmp s (c k) (-τ) := by
  rw [primeWhole, galerkin_memoryKernel, finiteCutAmp]
  rw [← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rot_log_eq_primeMode, Complex.normSq_eq_norm_sq]

/-- A finite cut amplitude at `-t` is the conjugate of its value at `t`. -/
theorem finiteCutAmp_neg (s : Finset Nat.Primes) (c : Nat.Primes → ℂ) (t : ℝ) :
    finiteCutAmp s c (-t) = conj (finiteCutAmp s c t) := by
  simp only [finiteCutAmp, map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [primeMode, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem finiteCutAmp_zero (s : Finset Nat.Primes) (c : Nat.Primes → ℂ) :
    finiteCutAmp s c 0 = ((∑ p ∈ s, ‖c p‖ ^ 2 : ℝ) : ℂ) := by
  simp [finiteCutAmp, primeMode]

/-- **The memory of a finite prime bath returns.** For every `ε > 0` and every `T₀` there is a
later time `τ > T₀` at which the memory kernel is within `ε` of its initial value. -/
theorem primeKernel_returns (s : Finset Nat.Primes) (ω : T.K → ℝ) (c : T.K → Nat.Primes → ℂ)
    (k : T.K) (a : Fin 3) {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ) :
    ∃ τ > T₀, ‖memoryKernel (primeWhole T s ω c) (k, a) τ -
      memoryKernel (primeWhole T s ω c) (k, a) 0‖ < ε := by
  obtain ⟨τ, hτ, hret, -⟩ := finiteCutAmp_recurrence s (c k) hε T₀
  refine ⟨τ, hτ, ?_⟩
  rw [primeWhole_memoryKernel, primeWhole_memoryKernel, neg_zero, finiteCutAmp_neg]
  have h0 : finiteCutAmp s (c k) 0 = conj (finiteCutAmp s (c k) 0) := by
    rw [finiteCutAmp_zero, Complex.conj_ofReal]
  rw [h0, ← map_sub, Complex.norm_conj]
  exact hret

/-- **A finite prime bath never forgets.** If any coupling of wavevector `k` is nonzero, the memory
kernel does not tend to `0` at late times. -/
theorem primeKernel_not_tendsto_zero (s : Finset Nat.Primes) (ω : T.K → ℝ)
    (c : T.K → Nat.Primes → ℂ) (k : T.K) (a : Fin 3) (hc : ∃ p ∈ s, c k p ≠ 0) :
    ¬ Tendsto (memoryKernel (primeWhole T s ω c) (k, a)) atTop (𝓝 0) := by
  intro hlim
  set K := memoryKernel (primeWhole T s ω c) (k, a)
  have hK0 : 0 < ‖K 0‖ := by
    obtain ⟨p, hp, hcp⟩ := hc
    have hpos : 0 < ∑ q ∈ s, ‖c k q‖ ^ 2 :=
      Finset.sum_pos' (fun q _ => sq_nonneg _) ⟨p, hp, by positivity⟩
    simp only [K, primeWhole_memoryKernel, neg_zero, finiteCutAmp_zero, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_pos.mpr hpos.ne'
  have hev := (Metric.tendsto_nhds.mp hlim) (‖K 0‖ / 2) (by positivity)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  obtain ⟨τ, hτ, hret⟩ := primeKernel_returns s ω c k a (half_pos hK0) T₀
  have h1 := hT₀ τ hτ.le
  rw [dist_zero_right] at h1
  have h2 : ‖K 0‖ ≤ ‖K τ‖ + ‖K τ - K 0‖ := by
    have := norm_sub_le (K τ) (K τ - K 0)
    rwa [sub_sub_cancel] at this
  linarith

/-- The memory kernel `K∞(τ) = Σ'_p |c(p)|² e^{-iτ log p}` of the infinite prime bath. -/
def infinitePrimeKernel (c : Nat.Primes → ℂ) (τ : ℝ) : ℂ := infCutAmp c (-τ)

/-- **The memory of the infinite prime bath drops on average.** With couplings normalised to
`Σ'_p |c(p)|² = 1` and no single prime carrying all of it, `|K∞(0)|² = 1` while the long-time mean
of `|K∞(τ)|²` is `Σ'_p |c(p)|⁴ < 1`. -/
theorem infinitePrimeKernel_drops {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2))
    (hnorm : ∑' p : Nat.Primes, ‖c p‖ ^ 2 = 1)
    (hnoDom : ∀ p : Nat.Primes, ‖c p‖ ^ 2 < 1) :
    ‖infinitePrimeKernel c 0‖ ^ 2 = 1 ∧
    Tendsto (fun T => Unification.TimeLineHull.timeAvg
      (fun τ => ‖infinitePrimeKernel c τ‖ ^ 2) T) atTop (𝓝 (∑' p : Nat.Primes, ‖c p‖ ^ 4)) ∧
    ∑' p : Nat.Primes, ‖c p‖ ^ 4 < 1 := by
  obtain ⟨-, -, h0, hmean, hlt⟩ := whole_conserved_cut_drops hc hnorm hnoDom
  have heven : (fun τ => ‖infinitePrimeKernel c τ‖ ^ 2) = fun τ => ‖infCutAmp c τ‖ ^ 2 := by
    funext τ
    exact infCutAmp_survival_energy_even hc τ
  refine ⟨?_, ?_, hlt⟩
  · simpa [infinitePrimeKernel] using h0
  · rw [heven]
    exact hmean

/-- **The viscous arrow.** The prime whole returns, along one sequence of times, to every state;
the memory of every finite prime bath returns; the memory of the infinite prime bath drops on
average. -/
theorem viscous_arrow (s : Finset Nat.Primes) (ω : T.K → ℝ) (c : T.K → Nat.Primes → ℂ)
    (k : T.K) (a : Fin 3) {d : Nat.Primes → ℂ}
    (hd : Summable (fun p : Nat.Primes => ‖d p‖ ^ 2))
    (hnorm : ∑' p : Nat.Primes, ‖d p‖ ^ 2 = 1)
    (hnoDom : ∀ p : Nat.Primes, ‖d p‖ ^ 2 < 1) :
    (∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ x : Unification.PrimeOrbitStates.State,
        Tendsto (fun n => Unification.PrimeOrbitStates.evolve (τ n) x) atTop (𝓝 x)) ∧
    (∀ ε > 0, ∀ T₀ : ℝ, ∃ τ > T₀, ‖memoryKernel (primeWhole T s ω c) (k, a) τ -
      memoryKernel (primeWhole T s ω c) (k, a) 0‖ < ε) ∧
    (‖infinitePrimeKernel d 0‖ ^ 2 = 1 ∧
      Tendsto (fun T => Unification.TimeLineHull.timeAvg
        (fun τ => ‖infinitePrimeKernel d τ‖ ^ 2) T) atTop (𝓝 (∑' p : Nat.Primes, ‖d p‖ ^ 4)) ∧
      ∑' p : Nat.Primes, ‖d p‖ ^ 4 < 1) :=
  ⟨HilbertSpine.OrbitSector.simultaneous_return,
    fun _ hε T₀ => primeKernel_returns s ω c k a hε T₀,
    infinitePrimeKernel_drops hd hnorm hnoDom⟩

#print axioms rot_log_eq_primeMode
#print axioms primeWhole_memoryKernel
#print axioms finiteCutAmp_neg
#print axioms finiteCutAmp_zero
#print axioms primeKernel_returns
#print axioms primeKernel_not_tendsto_zero
#print axioms infinitePrimeKernel_drops
#print axioms viscous_arrow

end Unification.OscillatorNavierStokes

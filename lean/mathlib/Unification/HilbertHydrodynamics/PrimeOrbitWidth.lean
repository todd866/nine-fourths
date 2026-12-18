import Unification.HilbertHydrodynamics.PrimeOrbitHull

/-!
# A fixed phase orbit requires no positive mean dimension

We verify a sufficient open-cover condition directly. At each resolution,
even the number of sets needed grows sublinearly in the observation
length. The order of such a cover is bounded by its size. In the cover
definition of mean dimension this gives rate zero. This calculation
uses no marker hypothesis or generic-observable theorem.
-/

noncomputable section
namespace Unification.PrimeOrbitStates

open Set Metric Filter

variable {E : Type*} [MetricSpace E]

/-- One finite open cover controls the images at every iterate. -/
theorem fixed_orbit_cover {K : Set E} (hK : IsCompact K) {F : E → E}
    (hF : Isometry F) {δ : ℝ} (hd : 0 < δ) :
    ∃ U : Finset (Set E), (∀ V ∈ U, IsOpen V) ∧ K ⊆ ⋃ V ∈ U, V ∧
      ∀ V ∈ U, ∀ j : ℕ, diam (F^[j] '' (V ∩ K)) < δ := by
  classical
  obtain ⟨C,_,hc,cover⟩ := hK.finite_cover_balls (show 0 < δ / 3 by positivity)
  refine ⟨hc.toFinset.image (fun x => ball x (δ / 3)), ?_, ?_, ?_⟩
  · intro V hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact isOpen_ball
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (cover hy)
    exact mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ (hc.mem_toFinset.mpr hx), hxy⟩
  · intro V hv j
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
    have hi : Isometry (F^[j]) := by
      induction j with
      | zero => exact isometry_id
      | succ j ih => exact ih.comp hF
    refine lt_of_le_of_lt (diam_le_of_forall_dist_le (show 0 ≤ 2 * (δ / 3) by positivity) ?_)
      (by linarith)
    rintro _ ⟨x,⟨hx,_⟩,rfl⟩ _ ⟨y,⟨hy,_⟩,rfl⟩
    rw [hi.dist_eq]
    have h₁ := mem_ball.mp hx
    have h₂ := mem_ball.mp hy
    linarith [dist_triangle_right x y z]

/-- This is stronger than sublinear cover order at every fixed scale.
The ambient open sets restrict to relatively open sets in the hull. -/
def SublinearOrbitCovers (K : Set E) (F : E → E) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in atTop,
    ∃ U : Finset (Set E), (∀ V ∈ U, IsOpen V) ∧ K ⊆ ⋃ V ∈ U, V ∧
      (∀ V ∈ U, ∀ j : ℕ, j < n → diam (F^[j] '' (V ∩ K)) < δ) ∧
      (U.card : ℝ) < r * n

theorem sublinear_of_isometry {K : Set E} (hK : IsCompact K)
    {F : E → E} (hF : Isometry F) : SublinearOrbitCovers K F := by
  intro δ hd r hr
  obtain ⟨U,ho,hc,hs⟩ := fixed_orbit_cover hK hF hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((U.card : ℝ) / r)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨U,ho,hc,fun V hv j _ => hs V hv j, ?_⟩
  rw [mul_comm, ← div_lt_iff₀ hr]
  exact hN.trans_le (by exact_mod_cast hn)

theorem evolve_preserves_dist (t : ℝ) : Isometry (evolve t) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  have hs : evolve t x - evolve t y = evolve t (x - y) := by
    apply lp.ext
    funext i
    change rotation t i • x i - rotation t i • y i = rotation t i • (x i - y i)
    exact (smul_sub _ _ _).symm
  rw [dist_eq_norm, hs, evolve_isometry, dist_eq_norm]

def orbitHull (x : State) := closure (range (fun t : ℝ => evolve t x))

theorem evolve_in_hull (x : State) (a : ℝ) : MapsTo (evolve a) (orbitHull x) (orbitHull x) := by
  apply MapsTo.closure _ (evolve_preserves_dist a).continuous
  rintro _ ⟨t,rfl⟩
  exact ⟨a + t, evolve_add a t x⟩

/-- This holds for every step, including zero, and for every fixed
square-summable preparation. The inverse step preserves the same hull. -/
theorem prime_orbit_cover_rate (x : State) (a : ℝ) :
    IsCompact (orbitHull x) ∧
    MapsTo (evolve a) (orbitHull x) (orbitHull x) ∧
    MapsTo (evolve (-a)) (orbitHull x) (orbitHull x) ∧
    SublinearOrbitCovers (orbitHull x) (evolve a) :=
  ⟨orbit_compact x, evolve_in_hull x a, evolve_in_hull x (-a),
    sublinear_of_isometry (orbit_compact x) (evolve_preserves_dist a)⟩

theorem prepared_cover_rate (σ : ℝ) (h : 1 < σ) (a : ℝ) :
    SublinearOrbitCovers (orbitHull (prepared σ h)) (evolve a) :=
  (prime_orbit_cover_rate _ _).2.2.2

/-- For every nonzero step, one of any two distinct prime phases has
no whole turn at any positive integer multiple of the step. This is
the arithmetic input to the circle-marker argument. -/
theorem aperiodic_prime_direction {p q : Nat.Primes} (hpq : p ≠ q)
    {a : ℝ} (ha : a ≠ 0) :
    ∃ r ∈ ({p,q} : Set Nat.Primes), ∀ n : ℕ, 0 < n → ∀ m : ℤ,
      (n : ℝ) * a * Primes.modeEnergy r ≠ 2 * Real.pi * m := by
  by_contra! h
  obtain ⟨n,hn,i,hi⟩ := h p (by simp)
  obtain ⟨k,hk,j,hj⟩ := h q (by simp)
  have hne : (k : ℝ) * n * a ≠ 0 := mul_ne_zero (by positivity) ha
  apply PrimePhaseCycles.no_common_period hpq hne
  refine ⟨(k : ℤ) * i, (n : ℤ) * j, ?_, ?_⟩
  · push_cast
    linear_combination (k : ℝ) * hi
  · push_cast
    linear_combination (n : ℝ) * hj

end Unification.PrimeOrbitStates

#print axioms Unification.PrimeOrbitStates.fixed_orbit_cover
#print axioms Unification.PrimeOrbitStates.sublinear_of_isometry
#print axioms Unification.PrimeOrbitStates.evolve_preserves_dist
#print axioms Unification.PrimeOrbitStates.evolve_in_hull
#print axioms Unification.PrimeOrbitStates.prime_orbit_cover_rate
#print axioms Unification.PrimeOrbitStates.prepared_cover_rate
#print axioms Unification.PrimeOrbitStates.aperiodic_prime_direction

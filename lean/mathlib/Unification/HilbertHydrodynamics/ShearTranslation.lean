import Unification.HilbertHydrodynamics.ShearPrediction
import Unification.HilbertHydrodynamics.ShearReciprocal

/-!
# A translation symmetry of the coupled system

The chosen shift reverses both the shear and the upper ray while leaving
the lower ray fixed. A forcing field and readout invariant under a shift
allow the entire oscillator trajectory to be retained after translation.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads OrbitSector Filter
open scoped Topology ComplexConjugate

def shift : Fin 3 → ℝ := ![0, -Real.pi, Real.pi / 2]

theorem shift_carrier : phaseFactor carrier shift = -1 := by
  have h : kDotReal carrier shift = Real.pi := by
    norm_num [kDotReal, carrier, shift, Fin.sum_univ_succ]
    ring
  rw [phaseFactor, h, mul_comm, Complex.exp_pi_mul_I]

theorem shift_low : phaseFactor (ray 2) shift = 1 := by
  have h : kDotReal (ray 2) shift = 0 := by
    norm_num [kDotReal, ray, shift, Fin.sum_univ_succ]
    ring
  simp [phaseFactor, h]

theorem shift_high : phaseFactor (ray 4) shift = -1 := by
  rw [← show carrier + ray 2 = ray 4 from sub_eq_zero.mp closes,
    phaseFactor_add, shift_carrier, shift_low, mul_one]

theorem translate_packet (T : Truncation) (b a : ℝ) :
    translate T shift (field T b (packet a)) = field T (-b) (packet (-a)) := by
  have hp (k : Wave) :
      phaseFactor k shift * positive (packet a) k = positive (packet (-a)) k := by
    by_cases hk : k ∈ Set.range ray
    · obtain ⟨n, rfl⟩ := hk
      by_cases h₂ : n = 2
      · subst n
        simp [positive_at, packet_at, shift_low]
      by_cases h₄ : n = 4
      · subst n
        simp [positive_at, packet_at, shift_high]
      simp [positive_at, packet_at, h₂, h₄]
    · simp [positive_off _ hk]
  have hs (k : Wave) :
      phaseFactor k shift * signal (packet a) k = signal (packet (-a)) k := by
    unfold signal
    rw [mul_add, hp, ← hp (-k), map_mul, phaseFactor_neg_eq_conj, starRingEnd_self_apply]
  have hb (k : Wave) : phaseFactor k shift * shear b k = shear (-b) k := by
    by_cases hc : k = carrier
    · subst k
      simp [shear, shift_carrier, show carrier ≠ -carrier by decide]
    by_cases hn : k = -carrier
    · subst k
      simp [shear, phaseFactor_neg, shift_carrier, show -carrier ≠ carrier by decide]
    simp [shear, hc, hn]
  funext k j
  fin_cases j <;> simp [translate, field, velocity, hs, hb]

theorem translate_solution {T : Truncation} {ν g ω γ : ℝ} {e : ModeField T}
    {F : ModeField T →ₗ[ℝ] ℝ} {u : ℝ → ModeField T} {q p : ℝ → ℝ}
    (h : Coupled T ν g ω γ e F u q p) (s : Fin 3 → ℝ)
    (he : translate T s e = e)
    (hF : ∀ w : ModeField T, IsReal T w → F (translate T s w) = F w) :
    Coupled T ν g ω γ e F (fun t => translate T s (u t)) q p := by
  let L : ModeField T →ₗ[ℝ] ModeField T :=
    { toFun := translate T s
      map_add' := by
        intro x y
        funext k
        exact smul_add _ _ _
      map_smul' := by
        intro r x
        funext k
        exact smul_comm (phaseFactor k.val s) r (x k) }
  have hv (w : ModeField T) :
      L (viscousTerm T ν w) = viscousTerm T ν (translate T s w) := by
    funext k
    exact smul_comm (phaseFactor k.val s) (-ν * (waveNormSq k.val : ℝ)) (w k)
  have hn (w : ModeField T) :
      L (navierQuad T w w) = navierQuad T (translate T s w) (translate T s w) :=
    (navierQuad_translate_equivariant T s w w).symm
  have he' : L e = e := he
  filter_upwards [h] with t ht
  obtain ⟨hi, hr, hu, hq, hp⟩ := ht
  refine ⟨translate_preserves_incomp T s hi, translate_preserves_real T s hr, ?_, hq, ?_⟩
  · have hd : HasDerivAt (fun r => translate T s (u r))
        (L ((-navierQuad T (u t) (u t) + viscousTerm T ν (u t)) - (g * p t) • e)) t :=
      L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu
    rw [map_sub, map_add, map_neg, map_smul, he', hn, hv] at hd
    exact hd
  · rw [hF (u t) hr]
    exact hp

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.shift_carrier
#print axioms HilbertSpine.ShearSector.shift_low
#print axioms HilbertSpine.ShearSector.shift_high
#print axioms HilbertSpine.ShearSector.translate_packet
#print axioms HilbertSpine.ShearSector.translate_solution

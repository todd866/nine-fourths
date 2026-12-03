"""Empirical separating-test and triad-phase analysis pipeline for Hypothesis H1.

Matches the exact algebraic conventions formalised in:
- ``Whole/SeparatingTest.lean`` (``Whole.separatingTest``)
- ``Unification/Triads.lean`` (``Triads.leray``, ``Triads.navierQuad``, ``Triads.triForm``,
  ``Triads.symTriForm``, ``Triads.nsSlicesC``, ``Triads.nsSlicesR``, ``Triads.translate``)
- ``Unification/PhaseCascade.lean`` (``PhaseCascade.modeNormSq``, ``PhaseCascade.fieldEnergy``,
  ``PhaseCascade.scaleFlux``, ``PhaseCascade.bicoherenceSq``, ``PhaseCascade.isPosWave``,
  ``PhaseCascade.posRep``, ``PhaseCascade.waveSign``, ``PhaseCascade.phaseSurrogate``,
  ``PhaseCascade.rademacherSurrogate``, ``PhaseCascade.SignSymmetricEnsemble``)
"""

from .triads import (
    TriadSet,
    adjugate_2x2,
    bicoherence_sq,
    bicoherence_triads,
    compute_triad_slices_batch,
    compute_triad_slices_exact,
    field_energy,
    is_pos_wave,
    leray_project_field,
    leray_project_vec,
    navier_quad_pseudospectral,
    pos_rep,
    scale_flux,
    select_band_triads,
    separating_test_2x2,
    sym_tri_form_on_triad,
    to_fourier,
    to_physical,
    tri_form_on_triad,
    wave_sign,
    witness_field_values,
)
from .surrogates import (
    gaussian_spectrum_matched_field,
    phase_surrogate_field,
    rademacher_surrogate_field,
    translate_field,
    two_point_sign_symmetric,
)
from .stats import H1TestConfig, H1TestResult, evaluate_h1_test
from .synthetic import (
    DNSResult,
    generate_coupled_triad_field,
    generate_gaussian_solenoidal_field,
    run_forced_ns_dns,
)

__all__ = [
    "TriadSet",
    "adjugate_2x2",
    "bicoherence_sq",
    "bicoherence_triads",
    "compute_triad_slices_batch",
    "compute_triad_slices_exact",
    "field_energy",
    "is_pos_wave",
    "leray_project_field",
    "leray_project_vec",
    "navier_quad_pseudospectral",
    "pos_rep",
    "scale_flux",
    "select_band_triads",
    "separating_test_2x2",
    "sym_tri_form_on_triad",
    "to_fourier",
    "to_physical",
    "tri_form_on_triad",
    "wave_sign",
    "witness_field_values",
    "gaussian_spectrum_matched_field",
    "phase_surrogate_field",
    "rademacher_surrogate_field",
    "translate_field",
    "two_point_sign_symmetric",
    "H1TestConfig",
    "H1TestResult",
    "evaluate_h1_test",
    "DNSResult",
    "generate_coupled_triad_field",
    "generate_gaussian_solenoidal_field",
    "run_forced_ns_dns",
]

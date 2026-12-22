import Whole

-- Smoke
#print axioms Whole.smoke_trace

-- BlockMul
#print axioms Whole.block_commutator
#print axioms Whole.recover_twice
#print axioms Whole.physicalP_skew
#print axioms Whole.physicalZ_skew
#print axioms Whole.physical_block
#print axioms Whole.physical_recovery
#print axioms Whole.field_four_products
#print axioms Whole.triangle_conjugation
#print axioms Whole.triangle_diagonal
#print axioms Whole.triangle_permutation

-- NoPointwiseLaw
#print axioms Whole.weight_single
#print axioms Whole.bilinear_zero_of_weights
#print axioms Whole.no_pointwise_law
#print axioms Whole.scalar_product_relabelling

-- FirstOrderLaw
#print axioms Whole.jetMatrix_mulVec
#print axioms Whole.jetMatrix_conjugation
#print axioms Whole.jetMatrix_preservesUnitBrackets
#print axioms Whole.jet_corner_shape
#print axioms Whole.jet_zero_of_corner
#print axioms Whole.jetContractions_preservesUnitBrackets
#print axioms Whole.first_order_classification
#print axioms Whole.first_order_equivariant_iff
#print axioms Whole.first_order_trace_free
#print axioms Whole.first_order_antisymmetrization

-- HigherOrder
#print axioms Whole.diagonal_weight_det
#print axioms Whole.no_higher_law_of_mod
#print axioms Whole.no_second_order_law
#print axioms Whole.no_third_order_law
#print axioms Whole.evalJet_diagonal
#print axioms Whole.jet_torus_of_sl
#print axioms Whole.no_higher_sl_law_of_mod
#print axioms Whole.no_second_order_sl_law
#print axioms Whole.no_third_order_sl_law

-- Bracket
#print axioms Whole.bracketLaw_apply
#print axioms Whole.bracket_relabelling
#print axioms Whole.bracket_constant
#print axioms Whole.bracket_constant_matrix

-- CutsVsWhole
#print axioms Whole.matTraceDual_injective
#print axioms Whole.matLeftMul_rank
#print axioms Whole.matRank_pos_of_ne_zero
#print axioms Whole.matLeftMul_rank_ge
#print axioms Whole.matRightMul_rank
#print axioms Whole.matRightMul_rank_ge
#print axioms Whole.matTraceSlice_eq_comp
#print axioms Whole.matTraceSlice_rank
#print axioms Whole.matTraceSlice_rank_ge
#print axioms Whole.diagLaw_single_ne_zero
#print axioms Whole.diagLaw_single_range
#print axioms Whole.diagLaw_single_rank
#print axioms Whole.cuts_do_not_fix_whole
#print axioms Whole.unital_flattening_ranks
#print axioms Whole.matrix_mul_flattening_ranks
#print axioms Whole.diag_law_flattening_ranks

-- SeparatingTest
#print axioms Whole.mul_adjugate_mul_of_diagonal
#print axioms Whole.separatingTest_simultaneous_diagonal
#print axioms Whole.continuous_separatingTest
#print axioms Whole.separatingTest_limit
#print axioms Whole.separatingTest_limit_real
#print axioms Whole.leftMulMatrix_apply
#print axioms Whole.leftMulMatrix_one
#print axioms Whole.leftMulMatrix_mul
#print axioms Whole.leftMulMatrix_sub
#print axioms Whole.separatingTest_witness_eq
#print axioms Whole.separatingTest_witness_entry
#print axioms Whole.separatingTest_witness_ne_zero
#print axioms Whole.separatingTest_witness_int_ne_zero
#print axioms Whole.separatingTest_witness_rat_ne_zero
#print axioms Whole.witness_not_limit_of_simultaneous_diagonal

-- Objections
#print axioms Whole.clockEquiv_symm
#print axioms Whole.clockEquiv_iff_triangles
#print axioms Whole.clockEquiv_entry_not_invariant
#print axioms Whole.sideExp_of_balance
#print axioms Whole.sideExp_one
#print axioms Whole.cellExp_eq_mul_sideExp
#print axioms Whole.cellExp_diffusive_iff
#print axioms Whole.cellExp_threeD_iff
#print axioms Whole.cellExp_families
#print axioms Whole.cellExp_counterexamples
#print axioms Whole.polarize_quadPlusLinear
#print axioms Whole.symBilinearOfQuad_eq
#print axioms Whole.symBilinearOfQuad_indep_linear
#print axioms Whole.symTensor_indep_linear
#print axioms Whole.triple_sum_factor
#print axioms Whole.ohmic_triangle_factor
#print axioms Whole.ohmic_triangle_sum_zero
-- Pure powers and divergence-free jets
#print axioms Whole.eval_axisJet
#print axioms Whole.axisJet_vanish
#print axioms Whole.eval_powerJet
#print axioms Whole.powerJet_vanish
#print axioms Whole.no_higher_sl_law
#print axioms Whole.no_higher_solenoidal_law_of_extension
#print axioms Whole.firstTable_entry
#print axioms Whole.eval_firstTable
#print axioms Whole.divergence_firstTable
#print axioms Whole.traceFreePart_apply
#print axioms Whole.first_solenoidal_law

-- Equivariant divergence-free projection
#print axioms Whole.jet_powers_injective
#print axioms Whole.jet_powers_degree
#print axioms Whole.jet_coeffs_polys
#print axioms Whole.jet_polys_coeffs
#print axioms Whole.jet_poly_homogeneous
#print axioms Whole.jet_eval_poly
#print axioms Whole.divergence_polynomial
#print axioms Whole.jet_sub_eval
#print axioms Whole.jet_sub_chain
#print axioms Whole.divergence_relabelling
#print axioms Whole.poly_div_apply
#print axioms Whole.poly_div_degree_zero
#print axioms Whole.poly_div_homogeneous
#print axioms Whole.radial_projection_homogeneous
#print axioms Whole.radial_projection_div
#print axioms Whole.solenoidal_projection_eval
#print axioms Whole.solenoidal_projection_fixed
#print axioms Whole.solenoidal_extension
#print axioms Whole.no_higher_solenoidal_law

-- ZeitlinSide
#print axioms Whole.selected_rows
#print axioms Whole.selected_cols
#print axioms Whole.sideLift_one_evaluation
#print axioms Whole.inverse_laplacian_field
#print axioms Whole.odd_predecessor_zero
#print axioms Whole.odd_stencil_half_lift
#print axioms Whole.cyclic_stencil_bijective
#print axioms Whole.odd_period_torus
#print axioms Whole.even_period_torus
#print axioms Whole.fourier_moments
#print axioms Whole.zeitlin_centered_kernel
#print axioms Whole.zeitlin_free_site_count
#print axioms Whole.zeitlin_minor_lift
#print axioms Whole.sphere_unperturbed_block
#print axioms Whole.cauchy_minor_unit
#print axioms Whole.odd_kernel_char_two
#print axioms Whole.sphere_double_node
#print axioms Whole.even_stencil_half_lift
#print axioms Whole.odd_local_half_side
#print axioms Whole.odd_torus_half_side
#print axioms Whole.odd_sphere_half_side
#print axioms Whole.sphere_pencil_finite_exceptions
#print axioms Whole.residue_minor_det
#print axioms Whole.phased_permanent_ne_zero
#print axioms Whole.sideLift_field_restriction
#print axioms Whole.side_polar_product_count
#print axioms Whole.odd_sphere_complex_half_side

-- ZeitlinKernel
#print axioms Whole.cleared_kernel_map
#print axioms Whole.cleared_kernel_unit_iff
#print axioms Whole.odd_root_specialization
#print axioms Whole.odd_lattice_kernel_unit
#print axioms Whole.choose_diagonal_sites
#print axioms Whole.centered_slice
#print axioms Whole.odd_centered_entry
#print axioms Whole.odd_centered_half_side

-- ZeitlinEven
#print axioms Whole.reciprocal_zeros
#print axioms Whole.separated_power_minor
#print axioms Whole.circle_coordinate_formula
#print axioms Whole.semicircle_squared_minor
#print axioms Whole.even_lattice_kernel_unit
#print axioms Whole.even_centered_entry
#print axioms Whole.even_centered_half_side

-- ZeitlinWeyl
#print axioms Whole.weyl_shift_basis
#print axioms Whole.odd_difference_phase
#print axioms Whole.parity_next_even
#print axioms Whole.parity_next_odd
#print axioms Whole.even_local_half_side
#print axioms Whole.even_standard_torus_half_side
#print axioms Whole.twisted_torus_half_side
#print axioms Whole.shift_conjugations
#print axioms Whole.reverse_shift_inverse
#print axioms Whole.weyl_conjugation_stencil

-- ZeitlinSphere
#print axioms Whole.sphere_regular_pencil
#print axioms Whole.sphere_compression_generic
#print axioms Whole.hermite_cardinal_data
#print axioms Whole.hermite_tangent_curvature
#print axioms Whole.spin_block_coefficients
#print axioms Whole.sphere_hermite_finite_exceptions
#print axioms Whole.sphere_compression_apply
#print axioms Whole.sphere_casimir_lift
#print axioms Whole.hermite_shear_inverse
#print axioms Whole.perturbed_spin_block
#print axioms Whole.even_sphere_half_side
#print axioms Whole.hermite_samples_bijective
#print axioms Whole.even_sphere_cyclic_half_side
#print axioms Whole.spin_monomials
#print axioms Whole.spin_scale_positive
#print axioms Whole.spin_scale_intertwines

-- SphericalBlock
#print axioms Whole.ZeitlinSphericalBlock.stream_skew
#print axioms Whole.ZeitlinSphericalBlock.stream_trace_zero
#print axioms Whole.ZeitlinSphericalBlock.stream_unused_right
#print axioms Whole.ZeitlinSphericalBlock.stream_unused_left
#print axioms Whole.ZeitlinSphericalBlock.commutator_readout
#print axioms Whole.ZeitlinSphericalBlock.stencil_readout
#print axioms Whole.ZeitlinSphericalBlock.extract_matrix_product
#print axioms Whole.ZeitlinSphericalBlock.stencil_skew
#print axioms Whole.ZeitlinSphericalBlock.localLaplacian_relabel
#print axioms Whole.ZeitlinSphericalBlock.zeitlinField_real_product

-- SphericalFlagFlow
#print axioms Whole.SphericalFlagFlow.band_add
#print axioms Whole.SphericalFlagFlow.band_sub
#print axioms Whole.SphericalFlagFlow.band_smul
#print axioms Whole.SphericalFlagFlow.band_weaken
#print axioms Whole.SphericalFlagFlow.band_mul
#print axioms Whole.SphericalFlagFlow.band_vanish
#print axioms Whole.SphericalFlagFlow.field_band
#print axioms Whole.SphericalFlagFlow.field_on_line
#print axioms Whole.SphericalFlagFlow.midpoint_sandwich
#print axioms Whole.SphericalFlagFlow.midpoint_on_flag
#print axioms Whole.SphericalFlagFlow.exact_orbit
#print axioms Whole.SphericalFlagFlow.localLaplacian_band
#print axioms Whole.SphericalFlagFlow.spinLaplacian_band
#print axioms Whole.SphericalFlagFlow.band_preimage
#print axioms Whole.SphericalFlagFlow.anchoredStream_field
#print axioms Whole.SphericalFlagFlow.anchoredStream_band
#print axioms Whole.SphericalFlagFlow.spin_field_on_line
#print axioms Whole.SphericalFlagFlow.spin_inverse_band
#print axioms Whole.SphericalFlagFlow.spin_exact_orbit
#print axioms Whole.SphericalFlagFlow.spin_midpoint

-- ZeroProductFidelity
#print axioms Whole.ZeroProductFidelity.balance_idempotent
#print axioms Whole.ZeroProductFidelity.zero_product_factor
#print axioms Whole.ZeroProductFidelity.relative_bilinear_rigidity
#print axioms Whole.ZeroProductFidelity.separatedLaw_apply
#print axioms Whole.ZeroProductFidelity.separated_relative_rank
#print axioms Whole.ZeroProductFidelity.polarized_relative_rank
#print axioms Whole.ZeroProductFidelity.quadratic_relative_rank
#print axioms Whole.ZeroProductFidelity.hardness_relative_rank

-- RecordGrid
#print axioms Whole.gridPhase_add
#print axioms Whole.gridPhase_orthogonality
#print axioms Whole.gridVolume_ne_zero
#print axioms Whole.phase_finite_duality
#print axioms Whole.interpolateGrid_at_site
#print axioms Whole.fillPlane_line_sum
#print axioms Whole.retained_site_count

-- RecordFourier
#print axioms Whole.cube_quadrature
#print axioms Whole.six_flux_products
#print axioms Whole.cube_flux_sample
#print axioms Whole.vertex_diagonal_upper
#print axioms Whole.upper_channel_count
#print axioms Whole.pressure_curl_cancel
#print axioms Whole.cubeFlux_atom
#print axioms Whole.curl_atom
#print axioms Whole.equalTime_add_left
#print axioms Whole.equalTime_add_right
#print axioms Whole.equalTime_sum_left
#print axioms Whole.equalTime_sum_right
#print axioms Whole.curl_symbol_second_difference
#print axioms Whole.gridPhase_shift_period

-- RecordRank
#print axioms Whole.record_count_limits
#print axioms Whole.exponent_of_power_limit
#print axioms Whole.k41_cutoff_power_limit
#print axioms Whole.k41_channel_exponents
#print axioms Whole.record_side_exponent
#print axioms Whole.record_restriction_trans
#print axioms Whole.record_reindex
#print axioms Whole.record_pad
#print axioms Whole.record_rank_le_iff
#print axioms Whole.matrix_side_le_rank
#print axioms Whole.diagonal_record_lower

-- RecordMatch
#print axioms Whole.packet_bandwidth
#print axioms Whole.velocityEncoder_apply
#print axioms Whole.maskedEncoder_apply
#print axioms Whole.curlSymbol_smul
#print axioms Whole.masked_pair_readout
#print axioms Whole.vertex_diagonal_lower
#print axioms Whole.retainedSpectrum_zero_vertical
#print axioms Whole.gridPhase_conjugate
#print axioms Whole.odd_centered_neg
#print axioms Whole.retainedSpectrum_conjugate
#print axioms Whole.encoded_velocities_solenoidal
#print axioms Whole.hermitian_packets
#print axioms Whole.encoded_velocities_hermitian
#print axioms Whole.hermitian_sample_real
#print axioms Whole.encoders_resolved
#print axioms Whole.leray_solenoidal
#print axioms Whole.leray_conjugate
#print axioms Whole.record_decoder_resolved
#print axioms Whole.record_finite_bounds
#print axioms Whole.vertex_separated_lower
#print axioms Whole.maximalRecordSide_greatest
#print axioms Whole.record_rank_sandwich
#print axioms Whole.k41_maximal_record_side
#print axioms Whole.record_side_nine_fourths

-- RecordEndpoint
#print axioms Whole.channel_cutoff_exists
#print axioms Whole.MatrixRankEndpoint.channels
#print axioms Whole.UniformChannelScale.vertex
#print axioms Whole.UniformVertexScale.rank
#print axioms Whole.uniform_vertex_iff_rank_endpoint
#print axioms Whole.uniform_vertex_iff_channels

-- WaveCollisions
#print axioms Whole.WaveCollisions.unpack_cross
#print axioms Whole.WaveCollisions.cross_total
#print axioms Whole.WaveCollisions.cross_closed
#print axioms Whole.WaveCollisions.forced_zero
#print axioms Whole.WaveCollisions.collision_bound
#print axioms Whole.WaveCollisions.collision_lower
#print axioms Whole.WaveCollisions.packing_with_zeros
#print axioms Whole.WaveCollisions.packing_bound
#print axioms Whole.WaveCollisions.tag_count
#print axioms Whole.WaveCollisions.cube_packing
#print axioms Whole.WaveCollisions.side_le_of_no_zeros

-- ZeitlinHardness
#print axioms Whole.separated_reindex
#print axioms Whole.product_reindex
#print axioms Whole.separated_naive
#print axioms Whole.separatedRank_nonempty
#print axioms Whole.zeitlin_upper
#print axioms Whole.quadraticCount_nonempty
#print axioms Whole.zeitlin_hardness
#print axioms Whole.separated_side_le_rank
#print axioms Whole.zeitlin_exponent
#print axioms Whole.zeitlin_upper_power
#print axioms Whole.zeitlin_corollary_A
#print axioms Whole.odd_torus_hardness
#print axioms Whole.odd_sphere_hardness
#print axioms Whole.odd_zeitlin_hardness
#print axioms Whole.even_zeitlin_hardness
#print axioms Whole.parity_odd_injective
#print axioms Whole.even_standard_torus_hardness
#print axioms Whole.twisted_torus_hardness
#print axioms Whole.even_sphere_hardness

-- BoolGates
#print axioms Whole.zmod_two_gate
#print axioms Whole.zmod_two_gate_coeff

-- BracketProduct
#print axioms Whole.product_not_through_bracket

-- K41RecordSide
#print axioms Whole.k41_balance_cutoff_eq
#print axioms Whole.k41_balance_floor_eventually_eq
#print axioms Whole.recordMatrixRank_exponent_pos
#print axioms Whole.k41_balance_maximal_record_side
#print axioms Whole.k41_balance_record_side_iff

-- SelfUpdateRecorder
#print axioms Whole.cubeFlux_swap
#print axioms Whole.equalTimeVertex_symm
#print axioms Whole.equalTimeVertex_smul_left
#print axioms Whole.resolvedVertex_symm
#print axioms Whole.resolvedVertex_add_left
#print axioms Whole.resolvedVertex_add_right
#print axioms Whole.resolvedVertex_smul_left
#print axioms Whole.resolvedVertex_smul_right
#print axioms Whole.mixedSecondDiff_resolvedVertex
#print axioms Whole.mixedSecondDiff_recorder
#print axioms Whole.exists_nonzero_scale_mem_open
#print axioms Whole.self_update_recorder_polarized_eq
#print axioms Whole.self_update_recorder_restriction
#print axioms Whole.self_update_recorder_lower
#print axioms Whole.retainedCount_ge_cube_div_eight
#print axioms Whole.self_update_recorder_k41_lower
#print axioms Whole.self_update_recorder_k41_exists_const

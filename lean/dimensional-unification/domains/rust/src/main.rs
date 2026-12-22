use dimensional_unification_domains::{
    cosmology_dark_bulk, criticality, finite_time_thermo, game_theory, landauer_bit,
    machine_learning, metric_graph_gravity, molecular_bio, neurophysiology, quantum_chemistry,
    quantum_error_correction, quantum_horizon, turbulence_fluids, K_B,
};

fn main() {
    let json_mode = std::env::args().any(|a| a == "--json");

    let (_, trace, ticks) = neurophysiology::simulate_channel(false, &[-50.0, -62.0, -75.0, -62.0]);
    let (d_eff, d_era, d_tot, mult) = neurophysiology::ingress_leverage(2, 6, 8, 0.25);
    let neuro_bit = landauer_bit(neurophysiology::BODY_TEMP_K);
    let neuro_atp_ratio = neurophysiology::atp_to_landauer_ratio();

    let (info, bl, rel) = molecular_bio::two_state_gibbs_fold(0.0, 1.2, 1.5);
    let proof_err = molecular_bio::proofreading_error(0.01, 3);

    let re = 1e6;
    let turb_axis = turbulence_fluids::k41_cells_per_axis(re);
    let turb_dof = turbulence_fluids::k41_dof_3d(re);
    let turb_bits = turbulence_fluids::k41_bits_needed(re);
    let turb_drop = turbulence_fluids::subgrid_heat_floor(300.0, 45, 22);

    let (k_min, _) =
        quantum_chemistry::sweep_goldilocks_curve(quantum_chemistry::STD_TEMP_K, 6, 0.3, 12);
    let chem_kj = quantum_chemistry::landauer_kj_per_mol(quantum_chemistry::STD_TEMP_K);

    let ml_direct = machine_learning::direct_1bit_translator_exists();
    let ml_dh = machine_learning::latent_2bit_roundtrip_entropy_delta([0.1, 0.25, 0.15, 0.5]);
    let ml_umin = machine_learning::finite_latent_is_unique_min(300.0, 2, 0.2, 8);

    let stiff = criticality::count_stiff_modes(1.0, 0.5, 1e-4, 100);
    let s10 = criticality::tur_min_entropy_production(K_B, 0.1);
    let s100 = criticality::tur_min_entropy_production(K_B, 0.01);
    let ising_xi = criticality::ising_2d_corr_length_nm(1.0, 0.01);
    let beta_c = criticality::ising_2d_beta_c();
    let (ising_eigs, _) = criticality::exact_ising_4x4_fim(beta_c, 1.0, 1.0, 0.0, 0.0);
    let ising_sloppy_ratio = ising_eigs[0] / ising_eigs[3];

    let inv_s2 = 1.0 / 2.0_f64.sqrt();
    let (pg, pb, pa, _) = quantum_horizon::stinespring_cnot_dephasing((inv_s2, 0.0), (inv_s2, 0.0));
    let (sb, sa, sh, sarea) =
        quantum_horizon::stinespring_full_chain((inv_s2, 0.0), (inv_s2, 0.0), 300.0);
    let area_bit = quantum_horizon::horizon_area_per_bits_m2(1);

    let (i0, i_mid, locked_mid, i_flat) = cosmology_dark_bulk::fold_crumple_relaxation_arch(1.5, 2.0);
    let r_gl = cosmology_dark_bulk::gravitational_luminous_ratio(1.0, 5.36);

    let qec_codes = quantum_error_correction::preset_codes();
    let steane = qec_codes[1];
    let surf7 = qec_codes[5];
    let qec_heat_15mk = steane.syndrome_heat_j(0.015);
    let qec_area_steane = steane.syndrome_area_m2();

    let ft_bit = landauer_bit(300.0);
    let ft_a_eff = finite_time_thermo::effective_alpha(300.0, 0.3, 0.25 * ft_bit, 1.0);
    let (ft_kmin, ft_vmin) =
        finite_time_thermo::sweep_finite_time_min(300.0, 6, 0.3, 0.2 * ft_bit, 0.25 * ft_bit, 1.0, 12);

    let (mg_stats, mg_grad) = metric_graph_gravity::evaluate_metric_graph(&[0, 2], &[1.0, 1.0], 1, 1, 300.0);

    let (_, _, gt_eq_heat) = game_theory::silent_equilibrium_cost();
    let (gt_states, gt_heat) = game_theory::strategy_interrogation_floor(8, 300.0);

    if json_mode {
        println!(
            "{{\n\
             \x20 \"neurophysiology\": {{\"body_temp_k\": {}, \"landauer_bit_j\": {:.6e}, \"atp_ratio\": {:.3}, \"spike_ticks\": {}, \"ingress_mult\": {}, \"leverage\": {:.4}, \"net_saving_j\": {:.6e}}},\n\
             \x20 \"molecular_bio\": {{\"proofreading_err\": {:.6e}, \"fold_info\": {:.6}, \"beta_l\": {:.6}, \"rel_ent\": {:.6}}},\n\
             \x20 \"turbulence_fluids\": {{\"re\": {:.1e}, \"axis_cells\": {:.4e}, \"dof_3d\": {:.4e}, \"bits\": {:.3}, \"subgrid_drop_j\": {:.6e}}},\n\
             \x20 \"quantum_chemistry\": {{\"landauer_kj_per_mol\": {:.6}, \"goldilocks_k_min\": {}}},\n\
             \x20 \"machine_learning\": {{\"direct_1bit_exists\": {}, \"roundtrip_dh\": {:.6e}, \"unique_min_m2\": {}}},\n\
             \x20 \"criticality\": {{\"fim_stiff_of_100\": {}, \"tur_10x_ratio\": {:.3}, \"ising_2d_xi_nm\": {:.3}, \"ising_4x4_beta_c\": {:.7}, \"ising_4x4_eigs\": [{:.6}, {:.6}, {:.6}, {:.6}], \"ising_4x4_sloppy_ratio\": {:.4}}},\n\
             \x20 \"quantum_horizon\": {{\"global_purity\": {:.6}, \"local_purity_before\": {:.6}, \"local_purity_after\": {:.6}, \"s_before_bits\": {:.6}, \"s_after_bits\": {:.6}, \"landauer_heat_300k_j\": {:.6e}, \"area_per_bit_m2\": {:.6e}, \"chain_area_m2\": {:.6e}}},\n\
             \x20 \"cosmology_dark_bulk\": {{\"r_gl\": {:.4}, \"arch_i0\": {:.4}, \"arch_i_mid\": {:.6}, \"arch_locked_mid\": {:.6}, \"arch_i_flat\": {:.4}}},\n\
             \x20 \"quantum_error_correction\": {{\"steane_syndrome_bits\": {}, \"steane_heat_15mk_j\": {:.6e}, \"steane_area_m2\": {:.6e}, \"surface_d7_syndrome_bits\": {}}},\n\
             \x20 \"finite_time_thermo\": {{\"alpha_eff\": {:.6}, \"goldilocks_k_min\": {}, \"floor_min_j\": {:.6e}}},\n\
             \x20 \"metric_graph_gravity\": {{\"site0_ticks\": {}, \"site1_ticks\": {}, \"max_area_grad_m2_per_m\": {:.6e}}},\n\
             \x20 \"game_theory\": {{\"silent_heat_j\": {:.6}, \"n8_states\": {}, \"n8_probe_heat_300k_j\": {:.6e}}}\n\
             }}",
            neurophysiology::BODY_TEMP_K,
            neuro_bit,
            neuro_atp_ratio,
            ticks,
            mult,
            d_era / d_eff,
            d_tot,
            proof_err,
            info,
            bl,
            rel,
            re,
            turb_axis,
            turb_dof,
            turb_bits,
            turb_drop,
            chem_kj,
            k_min,
            ml_direct,
            ml_dh,
            ml_umin,
            stiff,
            s100 / s10,
            ising_xi,
            beta_c,
            ising_eigs[0],
            ising_eigs[1],
            ising_eigs[2],
            ising_eigs[3],
            ising_sloppy_ratio,
            pg,
            pb,
            pa,
            sb,
            sa,
            sh,
            area_bit,
            sarea,
            r_gl,
            i0,
            i_mid,
            locked_mid,
            i_flat,
            steane.syndrome_bits(),
            qec_heat_15mk,
            qec_area_steane,
            surf7.syndrome_bits(),
            ft_a_eff,
            ft_kmin,
            ft_vmin,
            mg_stats[0].0,
            mg_stats[1].0,
            mg_grad,
            gt_eq_heat,
            gt_states,
            gt_heat
        );
        return;
    }

    println!("=== Dimensional Unification — Granular Science Evaluators (Rust std) ===");
    println!(
        "[Neurophysiology]  T=310.15K bit={:.3e}J  ATP/bit={:.1}x  spike_ticks={} trace={:?}  2->6 bits: mult={}x leverage={:.2}x (net={:.3e}J)",
        neuro_bit, neuro_atp_ratio, ticks, trace, mult, d_era / d_eff, d_tot
    );
    println!(
        "[MolecularBio]     proofread(q=0.01,r=3)={:.1e}  fold I={:.4} <= beta*L={:.4} (D={:.4})",
        proof_err, info, bl, rel
    );
    println!(
        "[TurbulenceFluids] Re=1e6  K41 axis={:.1e}  vol(Re^9/4)={:.2e}  bits={:.1}  subgrid_drop(half)={:.3e}J",
        turb_axis, turb_dof, turb_bits, turb_drop
    );
    println!(
        "[QuantumChemistry] T=298.15K Landauer={:.3} kJ/mol  Goldilocks unique min k={} (m=6)",
        chem_kj, k_min
    );
    println!(
        "[MachineLearning]  direct 1-bit x0->(x0^x1) exists={}  2-bit latent ΔH={:.1e}  unique_min(m=2)={}",
        ml_direct, ml_dh, ml_umin
    );
    println!(
        "[Criticality]      FIM stiff={}/100  TUR 10x={:.0}x  2D-Ising ξ={:.0}nm  4x4-FIM@βc=[{:.2}, {:.2}, {:.2}, {:.2}] ratio={:.1}x",
        stiff, s100 / s10, ising_xi, ising_eigs[0], ising_eigs[1], ising_eigs[2], ising_eigs[3], ising_sloppy_ratio
    );
    println!(
        "[QuantumHorizon]   CNOT global={:.1}  local {:.1}->{:.1}  S {:.1}->{:.1}b  ΔA/bit={:.3e} m² (chain={:.3e} m²)",
        pg, pb, pa, sb, sa, area_bit, sarea
    );
    println!(
        "[DarkBulk/Arch]    R_GL(Ω_DM/Ω_b=5.36)={:.2}  arch I: {:.1} -> {:.3} (L={:.3}) -> {:.1}",
        r_gl, i0, i_mid, locked_mid, i_flat
    );
    println!(
        "[QEC]              Steane [[7,1,3]] s={} heat(15mK)={:.3e}J ΔA={:.3e} m²  Surface d=7 s={}",
        steane.syndrome_bits(), qec_heat_15mk, qec_area_steane, surf7.syndrome_bits()
    );
    println!(
        "[FiniteTimeThermo] α_eff={:.3}  Goldilocks unique min k={} (m=6)  floor={:.3e}J",
        ft_a_eff, ft_kmin, ft_vmin
    );
    println!(
        "[MetricGraphGrav]  2-site delays=[0,2] ticks=[{},{}] max_grad={:.3e} m²/m",
        mg_stats[0].0, mg_stats[1].0, mg_grad
    );
    println!(
        "[GameTheory]       silent_heat={:.1}J  n=8: states={} probe_heat(300K)={:.3e}J",
        gt_eq_heat, gt_states, gt_heat
    );
}

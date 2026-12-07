#!/usr/bin/env python3
"""Compare `games` CLI output against independent Python Fraction and NumPy calculations."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess

import numpy as np

TOL = 1e-12


@dataclass
class Errors:
    count: int = 0
    absolute: float = 0.0
    relative: float = 0.0
    nonzero_references: int = 0
    relative_above_floor: float = 0.0

    def compare(self, actual, reference, *, exact=False):
        error = abs(actual - reference)
        self.count += 1
        self.absolute = max(self.absolute, float(error))
        if reference != 0:
            relative = float(error / abs(reference))
            self.relative = max(self.relative, relative)
            self.nonzero_references += 1
            if abs(reference) >= TOL:
                self.relative_above_floor = max(self.relative_above_floor, relative)
        if exact:
            assert error == 0, (actual, reference)
        else:
            assert math.isfinite(actual), actual
            assert error <= TOL * max(1.0, abs(reference)), (actual, reference)

    def row(self, label):
        relative = f"{self.relative:.3e}" if self.nonzero_references else "—"
        return f"| {label} | {self.count} | {self.absolute:.3e} | {relative} |"


def run(binary, *args):
    cmd = [str(binary), *map(str, args)]
    result = subprocess.run(cmd, check=True, capture_output=True, text=True)
    assert not result.stderr, result.stderr
    return json.loads(result.stdout)


def frac(obj):
    return Fraction(obj["num"], obj["den"])


def fmt_frac(q: Fraction) -> str:
    return f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def fmt_vec(vs) -> str:
    return ",".join(fmt_frac(Fraction(v)) for v in vs)


def fmt_mat(mat) -> str:
    return ";".join(fmt_vec(row) for row in mat)


def rk4_replicator_numpy(payoff: np.ndarray, x0: np.ndarray, dt: float, steps: int):
    def rhs(x):
        ax = payoff @ x
        return x * (ax - float(x @ ax))

    x = x0.astype(np.float64).copy()
    traj = [x.copy()]
    for _ in range(steps):
        k1 = rhs(x)
        k2 = rhs(x + 0.5 * dt * k1)
        k3 = rhs(x + 0.5 * dt * k2)
        k4 = rhs(x + dt * k3)
        x = x + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        x = x / np.sum(x)
        traj.append(x.copy())
    return traj


def kl_numpy(p: np.ndarray, q: np.ndarray) -> float:
    mask = p > 0.0
    return float(np.sum(p[mask] * np.log(p[mask] / q[mask])))


def check_core(binary):
    bimatrix_err = Errors()
    zerosum_err = Errors()
    eval_err = Errors()

    bimatrix_grid = [
        ([[3, 0], [5, 1]], [[3, 5], [0, 1]]),
        ([[1, -1], [-1, 1]], [[-1, 1], [1, -1]]),
        ([[3, 0], [1, 4]], [[0, 2], [3, 1]]),
        ([[3, 0], [0, 2]], [[2, 0], [0, 3]]),
        ([[0, 4], [1, 2]], [[0, 1], [4, 2]]),
        ([[4, 0], [3, 2]], [[4, 3], [0, 2]]),
    ]
    for u1_raw, u2_raw in bimatrix_grid:
        u1 = np.array([[Fraction(v) for v in r] for r in u1_raw], dtype=object)
        u2 = np.array([[Fraction(v) for v in r] for r in u2_raw], dtype=object)
        res = run(binary, "nash", "bimatrix", fmt_mat(u1_raw), fmt_mat(u2_raw))

        # Verify every returned equilibrium independently via exact Fraction matrix ops.
        for eq in res["equilibria"]:
            p = np.array([frac(x) for x in eq["row"]], dtype=object)
            q = np.array([frac(x) for x in eq["col"]], dtype=object)
            bimatrix_err.compare(sum(p), Fraction(1), exact=True)
            bimatrix_err.compare(sum(q), Fraction(1), exact=True)
            row_val = p @ u1 @ q
            col_val = p @ u2 @ q
            bimatrix_err.compare(frac(eq["row_payoff"]), row_val, exact=True)
            bimatrix_err.compare(frac(eq["col_payoff"]), col_val, exact=True)
            assert all(v <= row_val for v in (u1 @ q))
            assert all(v <= col_val for v in (p @ u2))

        # Verify canonical matches exact 2x2 indifference or first pure NE.
        pures = []
        for i in range(2):
            for j in range(2):
                if u1[1 - i, j] <= u1[i, j] and u2[i, 1 - j] <= u2[i, j]:
                    pures.append((i, j))
        canon = res["canonical"]
        if pures:
            i, j = pures[0]
            assert canon["is_pure"] is True
            bimatrix_err.compare(frac(canon["row"][i]), Fraction(1), exact=True)
            bimatrix_err.compare(frac(canon["col"][j]), Fraction(1), exact=True)
        else:
            a0 = u1[0, 0] - u1[1, 0]
            a1 = u1[1, 1] - u1[0, 1]
            b0 = u2[0, 0] - u2[0, 1]
            b1 = u2[1, 1] - u2[1, 0]
            q0 = a1 / (a0 + a1)
            p0 = b1 / (b0 + b1)
            assert canon["is_pure"] is False
            bimatrix_err.compare(frac(canon["row"][0]), p0, exact=True)
            bimatrix_err.compare(frac(canon["col"][0]), q0, exact=True)

    zerosum_grid = [
        ([[1, -1], [-1, 1]], Fraction(0)),
        ([[3, 0], [1, 4]], Fraction(2)),
        ([[4, 3], [1, 2]], Fraction(3)),
        ([[0, -1, 1], [1, 0, -1], [-1, 1, 0]], Fraction(0)),
        ([[4, 0, 3], [1, 5, 3]], Fraction(5, 2)),
        ([[0, -2, 1], [2, 0, -1], [-1, 1, 0]], Fraction(0)),
        ([[2, -1], [0, 3]], Fraction(1)),
    ]
    for mat_raw, expected_val in zerosum_grid:
        m = np.array([[Fraction(v) for v in r] for r in mat_raw], dtype=object)
        res = run(binary, "nash", "zerosum", fmt_mat(mat_raw))
        p = np.array([frac(x) for x in res["row"]], dtype=object)
        q = np.array([frac(x) for x in res["col"]], dtype=object)
        v = frac(res["value"])
        zerosum_err.compare(v, expected_val, exact=True)
        zerosum_err.compare(p @ m @ q, expected_val, exact=True)
        zerosum_err.compare(sum(p), Fraction(1), exact=True)
        zerosum_err.compare(sum(q), Fraction(1), exact=True)
        assert all(val <= v for val in (m @ q))
        assert all(val >= v for val in (p @ m))

    # Eval subcommand check.
    u1_e = np.array([[Fraction(3), Fraction(1)], [Fraction(2), Fraction(5)]], dtype=object)
    u2_e = np.array([[Fraction(2), Fraction(4)], [Fraction(3), Fraction(1)]], dtype=object)
    p_e = np.array([Fraction(1, 3), Fraction(2, 3)], dtype=object)
    q_e = np.array([Fraction(3, 4), Fraction(1, 4)], dtype=object)
    ev = run(binary, "nash", "eval", "3,1;2,5", "2,4;3,1", "1/3,2/3", "3/4,1/4")
    eval_err.compare(frac(ev["row_expected_payoff"]), p_e @ u1_e @ q_e, exact=True)
    eval_err.compare(frac(ev["col_expected_payoff"]), p_e @ u2_e @ q_e, exact=True)
    for got, exp in zip(ev["row_pure_payoffs"], u1_e @ q_e, strict=True):
        eval_err.compare(frac(got), exp, exact=True)
    for got, exp in zip(ev["col_pure_payoffs"], p_e @ u2_e, strict=True):
        eval_err.compare(frac(got), exp, exact=True)

    return {
        "2x2 Nash equilibria": bimatrix_err,
        "Zero-sum minimax": zerosum_err,
        "Mixed payoff evaluation": eval_err,
    }


def check_replicator(binary):
    disc_err = Errors()
    be_err = Errors()
    ess_state_err = Errors()
    ess_kl_err = Errors()
    pot_err = Errors()

    # Discrete replicator (exact Fraction + Baum-Eagon KL check).
    disc_cases = [
        ([[3, 1], [1, 2]], [Fraction(1, 4), Fraction(3, 4)], 3),
        ([[1, 1, 3], [3, 1, 1], [1, 3, 1]], [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)], 2),
    ]
    for mat_raw, x0, steps in disc_cases:
        a = np.array([[Fraction(v) for v in r] for r in mat_raw], dtype=object)
        res = run(binary, "replicator", "discrete", fmt_mat(mat_raw), fmt_vec(x0), steps)
        cur = np.array(x0, dtype=object)
        prev_f64 = None
        for idx, row in enumerate(res["orbit"]):
            mean = cur @ a @ cur
            for got, exp in zip(row["state"], cur, strict=True):
                disc_err.compare(frac(got), exp, exact=True)
            disc_err.compare(frac(row["mean_payoff"]), mean, exact=True)
            cur_f64 = np.array([float(v) for v in cur], dtype=np.float64)
            if prev_f64 is not None:
                kl_ref = kl_numpy(cur_f64, prev_f64)
                be_err.compare(row["kl_from_prev"], kl_ref)
            prev_f64 = cur_f64
            if idx < steps:
                cur = (cur * (a @ cur)) / mean
        if np.array_equal(a, a.T):
            assert len(res["baum_eagon"]) == steps
            for entry in res["baum_eagon"]:
                assert entry["inequality_holds"] is True
                w0 = float(frac(entry["fitness_before"]))
                lb_ref = w0 * math.exp(2.0 * entry["kl_step"])
                be_err.compare(entry["lower_bound"], lb_ref)

    # Continuous interior ESS trajectory.
    ess_mat = [[Fraction(-1, 5), Fraction(-1), Fraction(1)],
               [Fraction(1), Fraction(-1, 5), Fraction(-1)],
               [Fraction(-1), Fraction(1), Fraction(-1, 5)]]
    x_star = np.array([1.0 / 3.0] * 3, dtype=np.float64)
    x0_ess = np.array([0.5, 0.3, 0.2], dtype=np.float64)
    dt, steps = 0.02, 25
    res_ess = run(
        binary,
        "replicator",
        "ess",
        fmt_mat(ess_mat),
        "1/3,1/3,1/3",
        "1/2,3/10,1/5",
        dt,
        steps,
    )
    assert res_ess["is_interior_ess"] is True
    a_f64 = np.array([[float(v) for v in r] for r in ess_mat], dtype=np.float64)
    ref_traj = rk4_replicator_numpy(a_f64, x0_ess, dt, steps)
    for got, ref_x in zip(res_ess["trajectory"], ref_traj, strict=True):
        for g_xi, r_xi in zip(got["state"], ref_x, strict=True):
            ess_state_err.compare(g_xi, float(r_xi))
        ess_kl_err.compare(got["kl_div"], kl_numpy(x_star, ref_x))
        kl_d_ref = -float((x_star @ a_f64 @ ref_x) - (ref_x @ a_f64 @ ref_x))
        ess_kl_err.compare(got["kl_deriv"], kl_d_ref)

    # Exact potential game improving steps and bound.
    u1_p = [[4, 0], [3, 2]]
    u2_p = [[4, 3], [0, 2]]
    phi_p = [[4, 3], [3, 5]]
    res_pot = run(
        binary,
        "replicator",
        "potential",
        fmt_mat(u1_p),
        fmt_mat(u2_p),
        fmt_mat(phi_p),
        "0,1",
    )
    distinct_phi = {v for row in phi_p for v in row}
    pot_err.compare(res_pot["step_bound"], len(distinct_phi) - 1, exact=True)
    assert res_pot["reached_pure_nash"] is True
    assert res_pot["steps_taken"] <= res_pot["step_bound"]
    for step in res_pot["orbit"]:
        i, j = step["profile"]
        pot_err.compare(frac(step["potential"]), Fraction(phi_p[i][j]), exact=True)

    grid_phi = [[1, 2, 0], [3, 4, 5], [2, 6, 3]]
    grid_u1 = [[grid_phi[i][j] + [0, 1, -1][j] for j in range(3)] for i in range(3)]
    grid_u2 = [[grid_phi[i][j] + [2, 0, 1][i] for j in range(3)] for i in range(3)]
    res_pot3 = run(
        binary,
        "replicator",
        "potential",
        fmt_mat(grid_u1),
        fmt_mat(grid_u2),
        fmt_mat(grid_phi),
        "0,0",
    )
    pot_err.compare(res_pot3["step_bound"], len({v for r in grid_phi for v in r}) - 1, exact=True)
    assert res_pot3["reached_pure_nash"] is True
    for step in res_pot3["orbit"]:
        i, j = step["profile"]
        pot_err.compare(frac(step["potential"]), Fraction(grid_phi[i][j]), exact=True)

    return {
        "Discrete replicator steps": disc_err,
        "Baum-Eagon KL bounds": be_err,
        "ESS trajectory states": ess_state_err,
        "ESS KL divergence & deriv": ess_kl_err,
        "Potential game orbits & bounds": pot_err,
    }


def check_rps(binary):
    param_err = Errors()
    traj_err = Errors()
    inv_err = Errors()

    params = [
        (Fraction(-1, 2), Fraction(1), Fraction(1)),
        (Fraction(-1, 5), Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(3), Fraction(1)),
        (Fraction(1, 4), Fraction(2), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(1)),
        (Fraction(1, 2), Fraction(2), Fraction(1)),
        (Fraction(-1, 2), Fraction(1), Fraction(2)),
        (Fraction(1, 5), Fraction(1), Fraction(1)),
        (Fraction(1, 2), Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(2), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(3)),
    ]
    x0 = np.array([0.5, 0.3, 0.2], dtype=np.float64)
    center = np.array([1.0 / 3.0] * 3, dtype=np.float64)
    dt, steps = 0.02, 20

    for t, a, b in params:
        res = run(binary, "rps", fmt_frac(t), fmt_frac(a), fmt_frac(b), "1/2,3/10,1/5", dt, steps)
        lhs, rhs = 2 * t, a - b
        exp_regime = (
            "convergent_ess" if lhs < rhs else ("zero_sum_conserved" if lhs == rhs else "divergent_boundary")
        )
        assert res["regime"] == exp_regime
        assert res["center_is_ess"] == (lhs < rhs)
        param_err.compare(frac(res["center_payoff"]), (t + a - b) / 3, exact=True)
        coeff = t - (a - b) / 2
        param_err.compare(frac(res["kl_deriv_coeff"]), coeff, exact=True)

        mat = np.array(
            [[float(t), -float(b), float(a)],
             [float(a), float(t), -float(b)],
             [-float(b), float(a), float(t)]],
            dtype=np.float64,
        )
        ref_traj = rk4_replicator_numpy(mat, x0, dt, steps)
        for got, ref_x in zip(res["trajectory"], ref_traj, strict=True):
            for g_xi, r_xi in zip(got["state"], ref_x, strict=True):
                traj_err.compare(g_xi, float(r_xi))
            dsq = float(np.sum((ref_x - center) ** 2))
            inv_err.compare(got["dist_sq"], dsq)
            inv_err.compare(got["kl_div"], kl_numpy(center, ref_x))
            inv_err.compare(got["kl_deriv"], float(coeff) * dsq)
            inv_err.compare(got["product"], float(np.prod(ref_x)))

    return {
        "RPS exact parameters": param_err,
        "RPS trajectory states": traj_err,
        "RPS KL, dist_sq & product": inv_err,
    }


def check_game_choice(binary):
    exit_err = Errors()
    encl_err = Errors()
    seas_err = Errors()

    cap_cases = [
        (0, Fraction(20), [Fraction(3), Fraction(3), Fraction(3), Fraction(3)], [Fraction(11), Fraction(3), Fraction(3), Fraction(3)]),
        (1, Fraction(35, 2), [Fraction(2), Fraction(5, 2), Fraction(7, 2), Fraction(4)], [Fraction(5, 2), Fraction(15, 2), Fraction(7, 2), Fraction(4)]),
        (0, Fraction(10), [Fraction(2), Fraction(4), Fraction(3)], [Fraction(5), Fraction(3), Fraction(2)]),
    ]
    for leader, surplus, outside, payoffs in cap_cases:
        res = run(binary, "exit", "cap", leader, fmt_frac(surplus), fmt_vec(outside), fmt_vec(payoffs))
        mask = np.arange(len(outside)) != leader
        out_arr = np.array(outside, dtype=object)
        cap_ref = surplus - out_arr[mask].sum()
        exit_err.compare(frac(res["attainable_extraction"]), cap_ref, exact=True)
        alloc_ref = list(outside)
        alloc_ref[leader] = cap_ref
        for got, exp in zip(res["max_take_allocation"], alloc_ref, strict=True):
            exit_err.compare(frac(got), exp, exact=True)
        ir_ref = all(outside[i] <= payoffs[i] for i in range(len(outside)) if i != leader)
        assert res["is_stay_equilibrium"] == ir_ref

    encl_cases = [
        (0, Fraction(20), [Fraction(3), Fraction(3), Fraction(4), Fraction(2)], [Fraction(3), Fraction(2), Fraction(5, 2), Fraction(2)]),
        (1, Fraction(18), [Fraction(4), Fraction(1), Fraction(3), Fraction(2)], [Fraction(5), Fraction(1), Fraction(1), Fraction(2)]),
        (2, Fraction(25, 2), [Fraction(3, 2), Fraction(7, 2), Fraction(5)], [Fraction(0), Fraction(0), Fraction(0)]),
    ]
    for leader, surplus, before, after in encl_cases:
        res = run(binary, "exit", "enclosure", leader, fmt_frac(surplus), fmt_vec(before), fmt_vec(after))
        mask = np.arange(len(before)) != leader
        b_arr = np.array(before, dtype=object)
        a_arr = np.array(after, dtype=object)
        ext_b = surplus - b_arr[mask].sum()
        ext_a = surplus - a_arr[mask].sum()
        gain = (b_arr[mask] - a_arr[mask]).sum()
        encl_err.compare(frac(res["extraction_before"]), ext_b, exact=True)
        encl_err.compare(frac(res["extraction_after"]), ext_a, exact=True)
        encl_err.compare(frac(res["enclosure_gain"]), gain, exact=True)
        encl_err.compare(frac(res["complete_enclosure_extraction"]), surplus, exact=True)
        encl_err.compare(frac(res["complete_enclosure_gain"]), b_arr[mask].sum(), exact=True)

    seasonal_cases = [
        ([Fraction(4), Fraction(2), Fraction(2), Fraction(5)], Fraction(c))
        for c in (0, Fraction(3, 2), 2, Fraction(5, 2), 3, 4)
    ] + [
        ([Fraction(11, 2), Fraction(3, 2), Fraction(5, 4), Fraction(19, 4)], Fraction(7, 4)),
    ]
    for vals, cost in seasonal_cases:
        de, dh, ae, ah = vals
        res = run(binary, "exit", "seasonal", fmt_vec(vals), fmt_frac(cost))
        ind = res["individuals"][0]
        seas_err.compare(frac(ind["always_egalitarian"]), de + ae, exact=True)
        seas_err.compare(frac(ind["always_hierarchical"]), dh + ah, exact=True)
        seas_err.compare(frac(ind["seasonal_switch"]), de + ah - cost, exact=True)
        seas_err.compare(frac(ind["agg_hierarchy_gain"]), ah - ae, exact=True)
        seas_err.compare(frac(ind["disp_egalitarian_gain"]), de - dh, exact=True)
        assert ind["switch_beats_egalitarian"] == (cost < ah - ae)
        assert ind["switch_beats_hierarchical"] == (cost < de - dh)
        assert ind["switch_dominates_both"] == (cost < ah - ae and cost < de - dh)

    return {
        "Exit caps & allocations": exit_err,
        "Enclosure gains": encl_err,
        "Seasonal switching": seas_err,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="path to the built games binary")
    args = parser.parse_args()
    binary = args.binary.resolve()

    results = {
        **check_core(binary),
        **check_replicator(binary),
        **check_rps(binary),
        **check_game_choice(binary),
    }
    absolute = max(e.absolute for e in results.values())
    relative = max(e.relative for e in results.values())
    relative_above_floor = max(e.relative_above_floor for e in results.values())
    count = sum(e.count for e in results.values())

    print(f"""# Python and NumPy cross-check for games

Reproduce with `scripts/check-all.sh` from this crate. The script compares the
Rust `games` CLI against an independent Python implementation using exact
`fractions.Fraction` arithmetic for rational theorems (2x2 Nash equilibria,
zero-sum minimax saddle points, discrete replicator steps, exact potential
games, RPS parameters, exit caps, enclosure gains, and seasonal switching) and
NumPy (`@`, `np.log`, RK4 integration) for KL divergence, Baum–Eagon bounds,
and continuous replicator trajectories.

All {count} scalar comparisons passed. The maximum absolute error was
`{absolute:.3e}` and the maximum relative error was `{relative:.3e}`.
Floating-point comparisons require absolute error at most
`{TOL:g} × max(1, |reference|)`. Relative error uses `|reference|` and excludes
zero references; for reference magnitudes at least `{TOL:g}`, the maximum
relative error was `{relative_above_floor:.3e}`. All rational outputs, regime
classifications, best-response flags, and pure Nash equilibrium checks agreed
exactly.

| Quantity | Comparisons | Max absolute error | Max relative error |
|---|---:|---:|---:|""")
    for label, errors in results.items():
        print(errors.row(label))


if __name__ == "__main__":
    main()

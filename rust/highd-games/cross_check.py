"""Compare Rust learning, prediction and replicator flow with NumPy references."""

import argparse
import json
from pathlib import Path
import subprocess

import numpy as np

from rps_study import traces


def centered(values):
    return values - values.mean(axis=1, keepdims=True)


def numpy_step(alice, bob_by_profile, logits, tangent, alpha, beta):
    """Use common outcome coordinates for both payoff matrices."""
    e = np.exp(logits - logits.max(axis=1, keepdims=True))
    policies = e / e.sum(axis=1, keepdims=True)
    expected = np.stack((alice @ policies[1], bob_by_profile.T @ policies[0]))
    after = centered((1 - alpha) * logits + beta * expected)

    # Materialize the Jacobian of each softmax independently of the Rust Jv.
    a, b = [np.diag(p) - np.outer(p, p) for p in policies]
    va, vb = centered(tangent)
    change = np.stack((alice @ (b @ vb), bob_by_profile.T @ (a @ va)))
    after_tangent = centered((1 - alpha) * np.stack((va, vb)) + beta * change)
    return {"probabilities": policies, "logits": after, "tangent": after_tangent}


def check(binary):
    rng = np.random.default_rng(20261207)
    errors = {}
    with subprocess.Popen(
        [binary.resolve(), "map"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
    ) as process:
        for n in (2, 3, 7, 50, 200):
            for index, (alpha, beta, gamma) in enumerate((
                (0.0, 0.07, -1.0), (0.002, 0.07, -0.7), (0.015, 0.14, 0.0),
                (1.0, 1.3, 1.0), (0.8, 0.0, 0.5),
            )):
                alice = rng.normal(size=(n, n))
                bob = gamma * alice + np.sqrt(1 - gamma**2) * rng.normal(size=(n, n))
                logits = rng.normal(size=(2, n))
                if index == 3:
                    logits = 300 * logits + np.array([[2000.0], [-2000.0]])
                tangent = rng.normal(size=(2, n))
                for _ in range(32):
                    request = {
                        "n": n, "alice": alice.ravel().tolist(), "bob": bob.T.ravel().tolist(),
                        "alpha": alpha, "beta": beta, "logits": logits.ravel().tolist(),
                        "tangent": tangent.ravel().tolist(),
                    }
                    process.stdin.write(json.dumps(request) + "\n")
                    process.stdin.flush()
                    line = process.stdout.readline()
                    if not line:
                        raise RuntimeError("Rust map did not return a result")
                    rust = json.loads(line)
                    reference = numpy_step(alice, bob, logits, tangent, alpha, beta)
                    for field, values in reference.items():
                        actual = np.asarray(rust[field]).reshape(2, n)
                        np.testing.assert_allclose(actual, values, rtol=5e-12, atol=5e-12)
                        delta = np.abs(actual - values)
                        magnitude = np.abs(values)
                        nonzero = magnitude > 0
                        substantial = magnitude >= 1e-12
                        row = errors.setdefault(field, [0, 0.0, 0.0, 0.0])
                        row[0] += values.size
                        row[1] = max(row[1], delta.max())
                        row[2] = max(row[2], np.max(delta[nonzero] / magnitude[nonzero], initial=0))
                        row[3] = max(
                            row[3], np.max(delta[substantial] / magnitude[substantial], initial=0),
                        )
                    # Feed the NumPy orbit to both maps to isolate per-step error.
                    logits = reference["logits"]
                    tangent = reference["tangent"]
                    norm = np.linalg.norm(tangent)
                    if norm > 0:
                        tangent = tangent / norm
        process.stdin.close()
        if process.wait() != 0:
            raise RuntimeError("Rust map failed")
    return {
        field: dict(zip(("count", "max_abs", "max_rel_nonzero", "max_rel_ge_1e-12"), row))
        for field, row in errors.items()
    }


def check_rps(binary):
    requests = [
        dict(tie=tie, initial=[[0.5, 0.01 * k, 0.5 - 0.01 * k], [0.5, 0.25, 0.25]],
             dt=0.025, steps_per_sample=8, samples=50)
        for tie in (0.0, 0.25, 0.5) for k in (1, 4, 13, 25)
    ]
    tie = np.array([req["tie"] for req in requests])
    alice = np.array([[0, -1, 1], [1, 0, -1], [-1, 1, 0]]) + tie[:, None, None] * np.eye(3)
    bob = -alice.transpose(0, 2, 1)

    def derivative(p):
        x, y = p.transpose(1, 0, 2)
        payoffs = np.stack((np.einsum("bij,bj->bi", alice, y), np.einsum("bij,bj->bi", bob, x)), axis=1)
        return p * (payoffs - (p * payoffs).sum(axis=-1, keepdims=True))

    # A finer RK4 directly in policy coordinates checks the split logit flow.
    p = np.array([req["initial"] for req in requests])
    series = [p]
    dt = 0.0025
    for _ in range(50):
        for _ in range(80):
            a = derivative(p)
            b = derivative(p + dt * a / 2)
            c = derivative(p + dt * b / 2)
            d = derivative(p + dt * c)
            p = p + dt / 6 * (a + 2 * b + 2 * c + d)
        series.append(p)
    reference = np.stack(series, axis=1)
    actual = np.array([row["policies"] for row in traces(binary, requests)])
    np.testing.assert_allclose(actual, reference, rtol=0, atol=5e-8)
    return {"count": actual.size, "max_abs": np.max(np.abs(actual - reference))}


def uniforms(seed, tag):
    mask = (1 << 64) - 1
    step = 0x9E3779B97F4A7C15

    def mix(z):
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask
        return z ^ (z >> 31)

    state = mix((seed + step) & mask) ^ tag
    while True:
        state = (state + step) & mask
        yield (mix(state) >> 11) / 2**53


def check_ladder(binary):
    count = 0
    max_abs = 0.0
    for n in (7, 14):
        seed, samples = 19, 512
        result = subprocess.run(
            [binary.resolve(), "run"], text=True, capture_output=True, check=True,
            input=json.dumps(dict(n=n, gamma=-0.7, alpha=0.6, beta=0.3, seed=seed,
                                  burn=1024, samples=samples, ladder=True)) + "\n",
        )
        run = json.loads(result.stdout)
        assert run["observation"]["regime"] == "fixed_point"
        policies = np.array(run["observation"]["final_probabilities"]).reshape(2, n)
        draws = np.array([
            np.searchsorted(p.cumsum(), np.fromiter(uniforms(seed, tag), float, count=samples), side="right")
            for p, tag in zip(policies, (0x94F03A632BEA0517, 0x38A5555E537150C7))
        ])
        split = samples // 2
        for player, (p, tag) in enumerate(zip(policies, (0x0592E277EF9D56B0, 0xFF72DB04F22136CE))):
            actions, targets = draws[player], draws[player, split:]
            ladder = run["ladder"][player]
            frequencies = np.bincount(actions[:split], minlength=n)
            base = int(frequencies.argmax())

            def assert_score(score, choices):
                nonlocal max_abs, count
                expected = p[choices].mean()
                accuracy = (choices == targets).mean()
                ref = [accuracy, expected, accuracy - (base == targets).mean(), expected - p[base]]
                actual = [score[k] for k in ("accuracy", "expected_accuracy", "gain", "expected_gain")]
                np.testing.assert_allclose(actual, ref, rtol=0, atol=5e-13)
                max_abs = max(max_abs, np.max(np.abs(np.array(actual) - ref)))
                count += len(ref)

            assert_score(ladder["base"], np.full(len(targets), base))
            np.testing.assert_allclose(ladder["marginal_tv"], np.abs(frequencies / split - p).sum() / 2)
            for k in range(1, 5):
                windows = np.lib.stride_tricks.sliding_window_view(draws, k, axis=-1)
                for name, players in (("own", [player]), ("joint", [player, 1 - player])):
                    context = windows[players].transpose(1, 0, 2).reshape(windows.shape[1], -1)[:-1]
                    train, test = context[:split - k], context[split - k:]
                    labels, coverage = [], []
                    for row in test:
                        matching = actions[k:split][np.all(train == row, axis=-1)]
                        coverage.append(bool(matching.size))
                        labels.append(np.bincount(matching).argmax() if matching.size else base)
                    assert_score(ladder[name][k - 1], np.array(labels))
                    assert ladder[name + "_coverage"][k - 1] == np.mean(coverage)

            widths = [row["m"] for row in ladder["projected"]]
            assert widths == [2**i for i in range((n - 1).bit_length())] + [n]
            pairs_per_row = (n + 1) // 2
            uniforms_by_row = np.fromiter(uniforms(20261207, tag), float,
                                          count=widths[-2] * 2 * pairs_per_row)
            radii = np.sqrt(-2 * np.log1p(-uniforms_by_row[::2]))
            angles = 2 * np.pi * uniforms_by_row[1::2]
            gaussian = (radii[:, None] * np.stack((np.cos(angles), np.sin(angles)), axis=1))
            gaussian = gaussian.reshape(widths[-2], -1)[:, :n]
            basis, _ = np.linalg.qr(gaussian.T)
            logits = np.log(p) - np.log(p).mean()
            oracle = np.full(len(targets), p.argmax())
            assert_score(ladder["oracle"], oracle)
            for row in ladder["projected"]:
                assert_score(row["top"], oracle)
                axes = basis[:, :row["m"]]
                argmax = p.argmax() if row["m"] == n else (axes @ (axes.T @ logits)).argmax()
                assert_score(row["random"], np.full(len(targets), argmax))
    return {"count": count, "max_abs": max_abs}


def check_metatime(binary):
    rng = np.random.default_rng(20261207)
    linear_max_abs_coarse = 0.0
    linear_max_abs_fine = 0.0
    min_order_ratio = float("inf")
    energy_max_abs = 0.0
    spectral_max_abs = 0.0
    mixer_max_abs = 0.0
    linear_count = 0

    def build_h(res):
        d = len(res["omega"])
        h = np.diag(np.array(res["omega"], dtype=float))
        for j in range(d - 1):
            h[j, j + 1] += res["j_ring"]
            h[j + 1, j] += res["j_ring"]
        for a, b in res["long_pairs"]:
            h[a, b] += res["j_long"]
            h[b, a] += res["j_long"]
        return h

    def run_prop(req):
        out = subprocess.run(
            [binary.resolve(), "propagate"],
            input=json.dumps(req) + "\n",
            text=True, capture_output=True, check=True,
        )
        return json.loads(out.stdout)

    for d in (3, 8, 16, 32):
        for seed in (0, 7):
            for total_time in (2.37, 7.5):
                mix_vec = rng.normal(size=d).tolist()
                coarse = run_prop(dict(
                    d=d, seed=seed, stream=1, nonlinearity=0.0,
                    dt=0.05, total_time=total_time, mix_vector=mix_vec,
                ))
                fine = run_prop(dict(
                    d=d, seed=seed, stream=1, nonlinearity=0.0,
                    dt=0.025, total_time=total_time, mix_vector=mix_vec,
                ))
                h = build_h(coarse)
                psi0 = np.array(coarse["initial_re"]) + 1j * np.array(coarse["initial_im"])
                evals, evecs = np.linalg.eigh(h)
                psi_exact = evecs @ (np.exp(-1j * total_time * evals) * (evecs.T @ psi0))
                psi_coarse = np.array(coarse["final_re"]) + 1j * np.array(coarse["final_im"])
                psi_fine = np.array(fine["final_re"]) + 1j * np.array(fine["final_im"])
                err_c = float(np.max(np.abs(psi_coarse - psi_exact)))
                err_f = float(np.max(np.abs(psi_fine - psi_exact)))
                assert err_c < 5e-6, f"coarse error {err_c} at d={d}"
                assert err_f < 5e-7, f"fine error {err_f} at d={d}"
                assert err_c / max(err_f, 1e-16) > 14.0, f"order ratio {err_c/err_f}"
                linear_max_abs_coarse = max(linear_max_abs_coarse, err_c)
                linear_max_abs_fine = max(linear_max_abs_fine, err_f)
                min_order_ratio = min(min_order_ratio, err_c / err_f)
                linear_count += 2 * d

                h_psi0 = h @ psi0
                ref_energy = float(np.real(np.vdot(psi0, h_psi0)))
                ref_width = float(np.sqrt(max(0.0, np.real(np.vdot(h_psi0, h_psi0)) - ref_energy**2)))
                energy_max_abs = max(energy_max_abs, abs(coarse["initial_energy"] - ref_energy))
                spectral_max_abs = max(
                    spectral_max_abs,
                    abs(coarse["spectral_mean"] - ref_energy),
                    abs(coarse["spectral_width"] - ref_width),
                )
                np.testing.assert_allclose(coarse["initial_energy"], ref_energy, rtol=0, atol=1e-12)
                np.testing.assert_allclose(coarse["spectral_width"], ref_width, rtol=0, atol=1e-12)

                mv = np.array(mix_vec)
                mixed = np.array(coarse["mixed_vector"])
                unmixed = np.array(coarse["unmixed_vector"])
                np.testing.assert_allclose(np.linalg.norm(mixed), np.linalg.norm(mv), rtol=0, atol=1e-12)
                np.testing.assert_allclose(unmixed, mv, rtol=0, atol=1e-12)
                mixer_max_abs = max(mixer_max_abs, float(np.max(np.abs(unmixed - mv))))

    # Nonlinear Gross-Pitaevskii check against a fine NumPy RK4 integrator.
    nl_req = dict(d=8, seed=11, stream=2, nonlinearity=0.5, dt=0.025, total_time=3.0)
    nl_res = run_prop(nl_req)
    h_nl = build_h(nl_res)
    psi = np.array(nl_res["initial_re"]) + 1j * np.array(nl_res["initial_im"])
    rk_dt = 0.001

    def rhs(state):
        return -1j * (h_nl @ state + 0.5 * 8 * (np.abs(state) ** 2) * state)

    for _ in range(3000):
        k1 = rhs(psi)
        k2 = rhs(psi + 0.5 * rk_dt * k1)
        k3 = rhs(psi + 0.5 * rk_dt * k2)
        k4 = rhs(psi + rk_dt * k3)
        psi = psi + (rk_dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
    nl_actual = np.array(nl_res["final_re"]) + 1j * np.array(nl_res["final_im"])
    nl_max_abs = float(np.max(np.abs(nl_actual - psi)))
    assert nl_max_abs < 1e-6, f"nonlinear error {nl_max_abs}"

    return {
        "linear_count": linear_count,
        "linear_max_abs_dt005": linear_max_abs_coarse,
        "linear_max_abs_dt0025": linear_max_abs_fine,
        "min_fourth_order_ratio": min_order_ratio,
        "energy_max_abs": energy_max_abs,
        "spectral_max_abs": spectral_max_abs,
        "mixer_roundtrip_max_abs": mixer_max_abs,
        "nonlinear_rk4_max_abs": nl_max_abs,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    binary = parser.parse_args().binary
    print(json.dumps({**check(binary), "ladder_scores": check_ladder(binary),
                      "rps_policies": check_rps(binary),
                      "metatime_propagator": check_metatime(binary)}, indent=2))

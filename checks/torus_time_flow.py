"""Fixed-step integration of the finite Euler–Zeitlin vorticity equation.

Matrices use T(a,b) = D^a S^b and W' = [Δ⁻¹W,W]. Frequencies in the
point sensor are the centered integer representatives on the odd grid.
"""

import math
import operator

import numpy as np


class TorusFlow:
    def __init__(self, n, transverse_weight, sensor=(math.pi / 5, math.pi / 7)):
        self.n = operator.index(n)
        if self.n < 3 or self.n % 2 == 0:
            raise ValueError("n must be an odd integer at least three")
        if not math.isfinite(transverse_weight) or transverse_weight <= 0:
            raise ValueError("transverse_weight must be finite and positive")
        x, y = sensor
        if not math.isfinite(x) or not math.isfinite(y):
            raise ValueError("sensor coordinates must be finite")

        indices = np.arange(self.n)
        self.rows = indices[:, None]
        self.columns = (self.rows - indices) % self.n
        signed = np.where(indices <= self.n // 2, indices, indices - self.n)
        a, b = signed[:, None], signed[None, :]
        symbol = a**2 + transverse_weight * b**2
        self.inverse_symbol = np.zeros_like(symbol, dtype=float)
        np.divide(1.0, symbol, out=self.inverse_symbol, where=symbol != 0)
        self.sensor_weights = -1j * np.exp(1j * (math.pi * a * b / self.n + a * x + b * y))

    def initial_state(self):
        """W = X − X*, with X = T(1,0) + T(2,1)."""
        rows = self.rows[:, 0]
        x = np.zeros((self.n, self.n), dtype=complex)
        x[rows, rows] = np.exp(2j * math.pi * rows / self.n)
        x[rows, (rows - 1) % self.n] = np.exp(4j * math.pi * rows / self.n)
        return x - x.conj().T

    def coefficients(self, w):
        """Return Tr(T(a,b)* W)/N in wrapped FFT index order [a,b]."""
        return np.fft.fft(w[self.rows, self.columns], axis=0, norm="forward")

    def stream(self, w):
        coeffs = self.coefficients(w) * self.inverse_symbol
        psi = np.empty_like(w)
        psi[self.rows, self.columns] = np.fft.ifft(coeffs, axis=0, norm="forward")
        return psi

    def field(self, w):
        psi = self.stream(w)
        commutator = psi @ w - w @ psi
        # In the real form the commutator is skew-Hermitian. Remove roundoff
        # normal to this invariant subspace from the derivative at each stage.
        return 0.5 * (commutator - commutator.conj().T)

    def advance(self, w, h):
        k1 = self.field(w)
        k2 = self.field(w + (h / 2) * k1)
        k3 = self.field(w + (h / 2) * k2)
        k4 = self.field(w + h * k3)
        return w + (h / 6) * (k1 + 2 * k2 + 2 * k3 + k4)


def simulate(n, transverse_weight, sample_dt, sample_count, step,
             sensor=(math.pi / 5, math.pi / 7)):
    """Sample from time zero. Each sample interval must span whole RK4 steps.

    Return time, signal, energy and enstrophy arrays, and maximum drift and
    reality defects across the recorded states. The time step has the units
    of W' = [Δ⁻¹W,W] with the specified initial amplitudes.
    """
    sample_count = operator.index(sample_count)
    if sample_count < 1:
        raise ValueError("sample_count must be positive")
    if not all(math.isfinite(value) and value > 0 for value in (sample_dt, step)):
        raise ValueError("sample_dt and step must be finite and positive")
    substeps = round(sample_dt / step)
    if substeps < 1 or not math.isclose(substeps * step, sample_dt, rel_tol=1e-13):
        raise ValueError("sample_dt must be an integer multiple of step")

    flow = TorusFlow(n, transverse_weight, sensor)
    w = flow.initial_state()
    time = sample_dt * np.arange(sample_count)
    signal = np.empty(sample_count)
    energy = np.empty(sample_count)
    enstrophy = np.empty(sample_count)
    max_imaginary = 0.0
    max_skew = 0.0
    for index in range(sample_count):
        coeffs = flow.coefficients(w)
        sensor_value = np.sum(coeffs * flow.sensor_weights)
        power = np.abs(coeffs)**2 / 2
        signal[index] = sensor_value.real
        energy[index] = np.sum(power * flow.inverse_symbol)
        enstrophy[index] = np.sum(power)
        if not np.isfinite(enstrophy[index]) or not np.isfinite(sensor_value):
            raise FloatingPointError(f"nonfinite state at sample {index}, t={time[index]:g}")
        max_imaginary = max(max_imaginary, abs(sensor_value.imag))
        max_skew = max(max_skew, np.max(np.abs(w + w.conj().T)))
        if index + 1 < sample_count:
            for _ in range(substeps):
                w = flow.advance(w, step)

    diagnostics = {
        "max_relative_energy_drift": float(np.max(np.abs(energy - energy[0])) / energy[0]),
        "max_relative_enstrophy_drift": float(np.max(np.abs(enstrophy - enstrophy[0])) / enstrophy[0]),
        "max_sensor_imaginary": float(max_imaginary),
        "max_skew_defect": float(max_skew),
    }
    return {"time": time, "signal": signal, "energy": energy, "enstrophy": enstrophy,
            "diagnostics": diagnostics}

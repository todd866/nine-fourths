#!/usr/bin/env python3
"""Replay the physical-time experiment specified in docs/PRIME_TIME_PROTOCOL.md.

With NumPy installed, run this file directly. --output saves full peak and
invariant diagnostics as JSON. --controls-only runs the two analytic controls.
"""

import argparse
import json
from math import log, pi
from pathlib import Path

import numpy as np


SAMPLE_DT = 1 / 8
SAMPLE_COUNT = 8192
STEPS = (1/32, 1/64)
PRIME_RATIO = log(3) / log(2)
HARMONIC_RATIO = 3 / 2
DRIFT_LIMIT = 3e-5


def selected_pair(half_signal):
    """Return two resolved local FFT peaks according to the frozen rule."""
    size = len(half_signal)
    window = 0.5 * (1 - np.cos(2*pi*np.arange(size) / size))
    amplitude = 2 / window.sum() * np.abs(np.fft.rfft(window * (half_signal - half_signal.mean())))
    bin_width = 2*pi / (size * SAMPLE_DT)
    candidates = [
        i for i in range(8, len(amplitude)-1) if i*bin_width <= 6
        and amplitude[i] > amplitude[i-1] and amplitude[i] > amplitude[i+1]
    ]
    candidates.sort(key=lambda i: (-amplitude[i], i))
    if not candidates:
        return None
    first = candidates[0]
    second = next((i for i in candidates[1:] if abs(i-first) >= 4
                   and amplitude[i] >= amplitude[first]/10), None)
    if second is None:
        return None
    low, high = sorted((first, second))
    return {
        'bins': [low, high],
        'angular_frequencies': [low*bin_width, high*bin_width],
        'amplitudes': [float(amplitude[low]), float(amplitude[high])],
        'frequency_allowances': [[(i-1)*bin_width, (i+1)*bin_width] for i in (low, high)],
        'ratio': high/low,
        'ratio_allowance': [(high-1)/(low+1), (high+1)/(low-1)],
    }


def analyze_signal(signal):
    if len(signal) != SAMPLE_COUNT or not np.isfinite(signal).all():
        raise ValueError('A complete finite sensor time series is required.')
    return [selected_pair(half) for half in np.split(signal, 2)]


def contains(bounds, value):
    return bounds[0] <= value <= bounds[1]


def analytic_controls():
    times = np.arange(SAMPLE_COUNT) * SAMPLE_DT
    x = pi/5
    signals = {
        'transported_euler_shear': np.cos(2*(x-times)) + np.cos(3*(x-times)),
        'injected_prime_ratio': np.cos(2*times) + np.cos(2*PRIME_RATIO*times),
    }
    controls = {name: analyze_signal(signal) for name, signal in signals.items()}
    for name, pair_list in controls.items():
        for pair in pair_list:
            if pair is None:
                raise RuntimeError(f'Missing calibration peaks for {name}')
            bounds = pair['ratio_allowance']
            if (contains(bounds, PRIME_RATIO) != (name == 'injected_prime_ratio')
                    or contains(bounds, HARMONIC_RATIO) != (name == 'transported_euler_shear')):
                raise RuntimeError(f'Failed ratio discrimination for {name}: {bounds}')
    return controls


def classify(runs):
    reasons = []
    for run in runs:
        diagnostic = run['diagnostics']
        if any(not (0 <= diagnostic[key] < DRIFT_LIMIT) for key in
               ('max_relative_energy_drift', 'max_relative_enstrophy_drift')):
            reasons.append(f"Invariant drift at step {run['step']}")
    pairs = [pair for run in runs for pair in run['halves']]
    if any(pair is None for pair in pairs):
        reasons.append('At least one half-window has no qualifying pair')
    else:
        for index, label in enumerate(('Lower', 'Higher')):
            intervals = [pair['frequency_allowances'][index] for pair in pairs]
            if max(i[0] for i in intervals) > min(i[1] for i in intervals):
                reasons.append(f'{label} peaks do not share a common frequency allowance')
    if reasons:
        return {'verdict': 'unresolved', 'reasons': reasons}
    bounds = [pair['ratio_allowance'] for pair in pairs]
    if all(contains(b, PRIME_RATIO) and not contains(b, HARMONIC_RATIO) for b in bounds):
        return {'verdict': 'consistent', 'reasons': ['Stable pair distinguishes the candidate from 3/2']}
    if all(not contains(b, PRIME_RATIO) for b in bounds):
        return {'verdict': 'excluded for this leading pair', 'reasons': ['All four allowances exclude the candidate']}
    return {'verdict': 'unresolved', 'reasons': ['Ratio allowances do not separate the candidate consistently']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--controls-only', action='store_true')
    mode.add_argument('--refine-record', type=Path,
                      help='Retain the archived 1/64 run and compare with a new 1/128 trajectory')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    results = {'protocol_commit': 'e5bed03314eb6e535f9f9755986bdb4384d18034',
               'prime_ratio': PRIME_RATIO, 'harmonic_ratio': HARMONIC_RATIO,
               'bin_width': 2*pi/512, 'controls': analytic_controls()}
    if not args.controls_only:
        from torus_time_flow import simulate
        baseline = None
        if args.refine_record:
            baseline = json.loads(args.refine_record.read_text())
            if baseline.get('protocol_commit') != results['protocol_commit']:
                raise ValueError('Refinement input uses a different protocol')
            results['sensitivity_commit'] = '031e2bdb9a9e6891ddc44d5f8b29d541780eeff0'
        results['geometries'] = {}
        for weight in (1, 2):
            runs = []
            steps = STEPS
            if baseline is not None:
                previous = baseline['geometries'][str(weight)]['runs']
                runs = [run for run in previous if run['step'] == 1/64]
                if len(runs) != 1:
                    raise ValueError('Refinement input must contain one 1/64 run per geometry')
                steps = (1/128,)
            for step in steps:
                series = simulate(7, weight, SAMPLE_DT, SAMPLE_COUNT, step)
                if not np.array_equal(series['time'], np.arange(SAMPLE_COUNT)*SAMPLE_DT):
                    raise ValueError('Sample times differ from the protocol')
                runs.append({'step': step, 'diagnostics': series['diagnostics'],
                             'halves': analyze_signal(series['signal'])})
            results['geometries'][str(weight)] = {'runs': runs, **classify(runs)}
    encoded = json.dumps(results, indent=2, allow_nan=False) + '\n'
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end='')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Fetch a modest 256^3 single-timestep cutout from JHTDB ``isotropic1024coarse``.

DO NOT run on a metered connection without checking download size first.

Download Size Documentation
---------------------------
Dataset: Johns Hopkins Turbulence Database (JHTDB) ``isotropic1024coarse``
  - Full box: 1024^3 periodic grid on [0, 2*pi)^3, R_lambda ~ 433, float32 velocity (u, v, w).
  - Default cutout: 256^3 grid at 1 timestep (t_step = 500, t ~ 1.0, stationary turbulence).
  - Exact raw payload size:
        256 * 256 * 256 * 3 components * 4 bytes (float32)
        = 201,326,592 bytes
        = 192.00 MiB (~201.3 MB)
    Plus < 1 MiB HDF5 / NPZ metadata overhead (~193 MiB total).
  - Default mode ``strided`` (stride = [4, 4, 4] over [1, 1024]^3) returns an **exact periodic**
    256^3 full-box grid covering [0, 2*pi)^3 with zero boundary-discontinuity windowing artefacts,
    resolving the full inertial range k in [4, 24] well below k_Nyq = 128.
  - Optional mode ``subcube`` (stride = [1, 1, 1] over [1, 256]^3) downloads a contiguous local
    256^3 sub-cube of the exact same 192.00 MiB size (pass ``--tukey-alpha 0.15`` when analysing).

Authentication
--------------
Reads the JHTDB authorization token strictly from the environment variable
``JHTDB_AUTH_TOKEN`` (never hard-coded). Obtain a personal token from JHTDB
(https://turbulence.idies.jhu.edu/ -> request token).

Backends
--------
1. ``--backend giverny`` (default, JHTDB v2.0 official Python client ``givernylocal``):
   calls ``givernylocal.turbulence_dataset.turb_dataset`` + ``getCutout`` and saves a
   compressed/uncompressed ``.npz`` file containing ``u`` (shape ``(256, 256, 256, 3)``)
   plus cutout metadata.
2. ``--backend http`` (zero-dependency stdlib fallback using JHTDB HDF5 cutout endpoint):
   downloads the raw ``.h5`` cutout via HTTPS from
   ``https://turbulence.pha.jhu.edu/cutout/download.aspx/...`` with token passed in the
   configured URL path (only if the legacy HTTP cutout service is enabled for your token).
"""

from __future__ import annotations

import argparse
import os
import sys
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Tuple

import numpy as np

ENV_TOKEN_VAR = "JHTDB_AUTH_TOKEN"
DATASET_NAME = "isotropic1024coarse"
FULL_GRID_N = 1024
BYTES_PER_FLOAT32 = 4
N_VELOCITY_COMPONENTS = 3
LEGACY_HTTP_BASE = "https://turbulence.pha.jhu.edu/cutout/download.aspx"


@dataclass(frozen=True)
class CutoutSpec:
    """Exact specification of a JHTDB ``isotropic1024coarse`` velocity cutout."""

    dataset: str
    mode: str  # "strided" or "subcube"
    grid_n: int
    timestep: int  # 1-based JHTDB timestep index (1..5028 for isotropic1024coarse)
    x_range: Tuple[int, int]  # 1-based inclusive [start, end]
    y_range: Tuple[int, int]
    z_range: Tuple[int, int]
    strides: Tuple[int, int, int]

    @property
    def raw_bytes(self) -> int:
        return (
            self.grid_n
            * self.grid_n
            * self.grid_n
            * N_VELOCITY_COMPONENTS
            * BYTES_PER_FLOAT32
        )

    @property
    def raw_mib(self) -> float:
        return self.raw_bytes / (1024.0 * 1024.0)

    def legacy_http_url(self, token: str) -> str:
        """Build the JHTDB direct HTTP HDF5 cutout URL (token never logged or printed)."""
        t = self.timestep
        x0, x1 = self.x_range
        y0, y1 = self.y_range
        z0, z1 = self.z_range
        sx, sy, sz = self.strides
        return (
            f"{LEGACY_HTTP_BASE}/{token}/{self.dataset}/u/"
            f"{t},{t}/{x0},{x1}/{y0},{y1}/{z0},{z1}/{sx},{sy},{sz}/"
        )

    def redacted_http_url(self) -> str:
        """Build a token-redacted preview URL safe for logs and dry-run output."""
        return self.legacy_http_url(f"${{{ENV_TOKEN_VAR}}}")


def build_cutout_spec(
    grid_n: int = 256,
    timestep: int = 500,
    mode: str = "strided",
    origin: Tuple[int, int, int] = (1, 1, 1),
) -> CutoutSpec:
    """Validate and construct a modest cutout specification (capped at <= 256^3)."""
    if grid_n < 16 or grid_n > 256:
        raise ValueError(f"grid_n must be between 16 and 256 to keep downloads modest; got {grid_n}")
    if timestep < 1 or timestep > 5028:
        raise ValueError(f"isotropic1024coarse timestep must be in [1, 5028]; got {timestep}")

    if mode == "strided":
        if FULL_GRID_N % grid_n != 0:
            raise ValueError(
                f"For mode='strided', grid_n={grid_n} must evenly divide {FULL_GRID_N} "
                "(e.g. 64, 128, 256)."
            )
        stride = FULL_GRID_N // grid_n
        # 1-based inclusive range: 1, 1+stride, ..., 1+(grid_n-1)*stride = FULL_GRID_N - stride + 1
        end = 1 + (grid_n - 1) * stride
        return CutoutSpec(
            dataset=DATASET_NAME,
            mode=mode,
            grid_n=grid_n,
            timestep=timestep,
            x_range=(1, end),
            y_range=(1, end),
            z_range=(1, end),
            strides=(stride, stride, stride),
        )

    if mode == "subcube":
        ox, oy, oz = origin
        for axis_name, o in zip(("x", "y", "z"), (ox, oy, oz)):
            if o < 1 or o + grid_n - 1 > FULL_GRID_N:
                raise ValueError(
                    f"subcube {axis_name}-origin {o} with grid_n={grid_n} exceeds [1, {FULL_GRID_N}]"
                )
        return CutoutSpec(
            dataset=DATASET_NAME,
            mode=mode,
            grid_n=grid_n,
            timestep=timestep,
            x_range=(ox, ox + grid_n - 1),
            y_range=(oy, oy + grid_n - 1),
            z_range=(oz, oz + grid_n - 1),
            strides=(1, 1, 1),
        )

    raise ValueError(f"Unknown mode '{mode}'; expected 'strided' or 'subcube'")


def require_auth_token(env_var: str = ENV_TOKEN_VAR) -> str:
    """Read the JHTDB authorization token strictly from the environment."""
    token = os.environ.get(env_var, "").strip()
    if not token:
        raise RuntimeError(
            f"Missing JHTDB authorization token. Export {env_var} in your shell before running:\n"
            f"  export {env_var}='<your-jhtdb-token>'\n"
            "Never hard-code tokens in source files or commit them to git."
        )
    return token


def fetch_via_giverny(spec: CutoutSpec, token: str, out_path: Path) -> Path:
    """Fetch cutout using JHTDB v2.0 ``givernylocal`` Python client and save as ``.npz``."""
    try:
        from givernylocal.turbulence_dataset import turb_dataset  # type: ignore
        from givernylocal.turbulence_toolkit import getCutout  # type: ignore
    except ImportError as exc:
        raise ImportError(
            "Backend 'giverny' requires the official JHTDB v2 client 'givernylocal' "
            "(pip install givernylocal), or use '--backend http' for direct HDF5 download."
        ) from exc

    dataset = turb_dataset(
        dataset_title=spec.dataset,
        output_path=str(out_path.parent),
        auth_token=token,
    )
    axes_ranges = np.array(
        [
            [spec.x_range[0], spec.x_range[1]],
            [spec.y_range[0], spec.y_range[1]],
            [spec.z_range[0], spec.z_range[1]],
        ],
        dtype=np.int64,
    )
    strides = np.array(spec.strides, dtype=np.int64)

    result = getCutout(
        dataset,
        "velocity",
        spec.timestep,
        axes_ranges,
        strides,
    )
    # givernylocal returns an xarray DataArray / Dataset or ndarray with shape (z, y, x, 3)
    if hasattr(result, "values"):
        u = np.asarray(result.values, dtype=np.float32)
    elif hasattr(result, "to_array"):
        u = np.asarray(result.to_array().values, dtype=np.float32)
    else:
        u = np.asarray(result, dtype=np.float32)

    if u.ndim == 5 and u.shape[0] == 1:
        u = u[0]
    if u.shape != (spec.grid_n, spec.grid_n, spec.grid_n, 3):
        raise RuntimeError(
            f"Unexpected cutout array shape {u.shape}; expected ({spec.grid_n}, {spec.grid_n}, {spec.grid_n}, 3)"
        )

    # Reorder (z, y, x, 3) -> (x, y, z, 3), components unchanged, and record the preregistered check.
    from h1_dns.axes import DIVERGENCE_LIMIT, low_k_relative_divergence, to_xyz

    u = to_xyz(u)
    rel_div = low_k_relative_divergence(u)
    print(f"low-k relative divergence after reordering to (x, y, z): {rel_div:.4f}")
    if rel_div > DIVERGENCE_LIMIT:
        print(
            f"WARNING: above the preregistered limit {DIVERGENCE_LIMIT}; this frame is excluded "
            "from analysis (PREREGISTRATION.md, amendment 2)."
        )

    out_path.parent.mkdir(parents=True, exist_ok=True)
    np.savez(
        out_path,
        u=u,
        axes="xyz",
        low_k_rel_div=rel_div,
        dataset=spec.dataset,
        mode=spec.mode,
        timestep=spec.timestep,
        x_range=np.array(spec.x_range, dtype=np.int64),
        y_range=np.array(spec.y_range, dtype=np.int64),
        z_range=np.array(spec.z_range, dtype=np.int64),
        strides=np.array(spec.strides, dtype=np.int64),
    )
    return out_path


def fetch_via_http(spec: CutoutSpec, token: str, out_path: Path, timeout: int = 300) -> Path:
    """Fetch raw HDF5 cutout via JHTDB HTTPS cutout endpoint using stdlib urllib."""
    url = spec.legacy_http_url(token)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    req = urllib.request.Request(url, headers={"User-Agent": "h1-dns-fetch/1.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp, out_path.open("wb") as fh:
        while True:
            chunk = resp.read(1024 * 1024)
            if not chunk:
                break
            fh.write(chunk)
    return out_path


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Fetch a single-time 256^3 velocity cutout from JHTDB isotropic1024coarse."
    )
    p.add_argument(
        "--out",
        type=Path,
        default=Path("data/jhtdb_iso1024_t500_256_strided.npz"),
        help="Output file path (.npz for giverny backend, .h5 for http backend)",
    )
    p.add_argument(
        "--grid-n",
        type=int,
        default=256,
        help="Cutout grid size per axis (<= 256; default: 256 -> 192.0 MiB raw)",
    )
    p.add_argument(
        "--timestep",
        type=int,
        default=500,
        help="1-based JHTDB timestep index in [1, 5028] (default: 500)",
    )
    p.add_argument(
        "--mode",
        choices=("strided", "subcube"),
        default="strided",
        help="strided=full periodic [0,2pi)^3 box with stride 4 (default); subcube=contiguous local cube",
    )
    p.add_argument(
        "--backend",
        choices=("giverny", "http"),
        default="giverny",
        help="Download backend: giverny (JHTDB v2 givernylocal -> .npz) or http (direct HDF5 -> .h5)",
    )
    p.add_argument(
        "--dry-run",
        action="store_true",
        help="Print cutout spec, exact download size, and redacted URL without contacting JHTDB",
    )
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    spec = build_cutout_spec(grid_n=args.grid_n, timestep=args.timestep, mode=args.mode)

    print(f"Dataset:       {spec.dataset}")
    print(f"Mode:          {spec.mode}")
    print(f"Grid:          {spec.grid_n}^3 x 3 float32 velocity components")
    print(f"Timestep:      {spec.timestep} (single snapshot)")
    print(f"Axes ranges:   x={spec.x_range}, y={spec.y_range}, z={spec.z_range}")
    print(f"Strides:       {spec.strides}")
    print(f"Download size: {spec.raw_bytes:,} bytes ({spec.raw_mib:.2f} MiB raw, ~{spec.raw_mib + 1.0:.1f} MiB on disk)")
    print(f"Backend:       {args.backend}")
    print(f"Output path:   {args.out}")
    if args.backend == "http":
        print(f"Endpoint URL:  {spec.redacted_http_url()}")

    if args.dry_run:
        print("\n[dry-run] No network request issued.")
        return 0

    token = require_auth_token()
    if args.backend == "giverny":
        saved = fetch_via_giverny(spec, token, args.out)
    else:
        saved = fetch_via_http(spec, token, args.out)
    print(f"\nSaved cutout to {saved} ({saved.stat().st_size:,} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

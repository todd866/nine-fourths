# Unabsorbed light against the observations

Scripts behind [docs/UNABSORBED_LIGHT.md](../../docs/UNABSORBED_LIGHT.md). Run from the repository root:

    uv run --with numpy --with scipy --with camb python analysis/unabsorbed_light/run_all.py

(about two minutes). It writes `results.json` here and prints it.

- `bbn.py`: neutron freeze-out and the helium fraction for an expansion rate sourced by f-weighted radiation (Born-approximation weak rates; differences against the code's own standard run are used).
- `cosmo.py`: expansion from today back to z = 10⁷ with f-weighted photons and neutrinos, under the null–null closure ("R") and the naive Friedmann closure; sound horizon, θ*, damping-to-sound ratio, superhorizon potential change (early ISW proxy), free-streaming fraction. CAMB is used only for the standard ionisation history x_e(z), the opacity and z*; its sources are not modified (no Fortran compiler on the worker).
- `run_all.py`: the classifications A, B, C, C+ν and the standard case, each under both closures; measured values (from memory) and tensions.

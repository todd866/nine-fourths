# Reproducing the orbit-distance experiment

Run these commands from this directory with Python 3, NumPy and Matplotlib installed. The archived computation used CPython 3.14.7, NumPy 2.4.1 and Matplotlib 3.10.8. The script takes no random samples.

```sh
python3 check_readout_obstruction.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 orbit_distance.py
```

The default output directory is `../results`. To reproduce the run in a separate directory, pass `--results /path/to/output`. To regenerate the vector figure and the LaTeX table rows from the archived CSV and JSON without solving Euler again, run:

```sh
python3 orbit_distance.py --plot-only
```

The solver advances the six-mode datum to time 0.08 with classical RK4 and a dealiased Fourier product. The two runs use grid sides 195 and 225, respectively, with 80 and 160 uniform time steps. On each grid of side $G$ the solver retains the centered square $|k|_\infty\le\lfloor(G-1)/3\rfloor$. Both runs carry all modes in the largest requested projection, $|k|_\infty\le63$. Refinement is checked on that whole projection. The cubic limit in the figure is evaluated separately by differentiating the fine Fourier reference in space. A second evolution on the fine grid starts from two cosine modes on the unit Laplacian shell. The continuum velocity transports this vorticity along its own level sets, so its exact orbit distance is zero.

The distance is the RMS difference of the sorted eigenvalues of the initial and final periodic Weyl matrices. The CSV records this distance, its ratio to $h^2$, the signed cubic trace defect divided by $h^2$, the coarse/fine Fourier coefficient discrepancy, and the stationary-control distance for each matrix size. The JSON records both continuum cubic estimates, the exact rational jet calculation, grid parameters and software versions. Floating-point results may differ in their last digits across FFT and eigensolver implementations.

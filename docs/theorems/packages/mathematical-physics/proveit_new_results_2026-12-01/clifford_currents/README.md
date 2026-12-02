# Sharp curvature costs and exact shell filling for noncommuting matrix currents

This package develops the higher-dimensional question explicitly left open in
ProveIt's one-dimensional matrix-current note. The new results have complete
human-readable proofs. They use standard Fourier analysis, Clifford matrix
algebra, and elementary convexity; they do not rely on an unverified sharp
Lieb–Thirring input.

## Main statements

Work on the torus `(R / 2πZ)^d` with probability-normalized measure and kinetic
operator `−Δ`. Let Hermitian matrices `C_i` obey
`C_i C_j + C_j C_i = 2 δ_ij I_m`. Prescribe density `ρ I_m` and currents
`J_i = ρ a_i C_i`, in the ensemble class `0 ≤ Γ ≤ I`.

For `S = sum |a_i|` and `0 < ρ ≤ 1`, the exact minimum `F` satisfies

- `m ρ S² ≤ F ≤ m ρ [S² + {S}(1−{S})]`;
- `F = m ρ S` for `0 ≤ S ≤ 1`;
- `F = m ρ S²` whenever `S` is an integer.

The lower quadratic energy is the pointwise current cost plus the exact
commutator expression

`ρ sum_i tr(A_i²) + ρ sum_{i<j} tr|−i[A_i,A_j]|`, where `A_i = a_i C_i`.

For equal currents `a_i = a`, the paper solves the minimum for **every** `ρ > 0`.
It reduces the matrix problem exactly to a scalar capacitated moment problem on
signed lattice radii. The occupations fill an interval of radii, with at most
two partially occupied boundary shells. Explicit dual variables certify the
answer. In the dilute range, `F/(mρ)` is the linear interpolation of `r²` on
lattice radii at `r = d|a|`.

Example: three Pauli currents `J_i = ρ σ_i/3` with two internal states require
exact energy `2ρ`. Their charge currents vanish, and their pointwise matrix
current cost is only `2ρ/3`. The exact extra energy is the commutator cost.

## Files

- `paper.tex`, `paper.pdf`: full manuscript and compiled version.
- `checks/verify.py`, `checks/results.json`: exact finite algebra checks,
  independent numerical linear programming, and recorded results.
- `make_figures.py`, `figures/shell_law.pdf`, `figures/shell_law.png`: formula plots.
- `provenance/source_manifest.json`: pinned sources and dependency boundary.
- `provenance/novelty_and_review.md`: comparison and scope of the novelty claim.
- `requirements.txt`: Python dependencies for checks and figure regeneration.
- `build.sh`: rebuild instructions for a standard TeX installation.

## Reproduce

```sh
python3 checks/verify.py
python3 make_figures.py
bash build.sh
```

The code requires Python 3 with NumPy, SciPy, SymPy, and Matplotlib. The PDF uses
ordinary pdfLaTeX with standard AMS, Latin Modern, geometry, microtype, graphicx,
booktabs, enumitem, fancyhdr, needspace, xcolor, and hyperref packages.

## Verification status

All finite checks passed: 139 exact Clifford relation/trace pairs, 45 complete
lattice shells containing 1,012 nonzero lattice points, six exact anisotropic
extremizer and curvature cases, and 72 independent scalar-LP comparisons with
full matrix reconstruction. The largest full matrix/energy residual was below
`4e-13`. These are finite checks; the universal results are established by the
paper's proofs, not by the computations. No completed Lean proof is claimed.

The main results are proposed new contributions relative to the inspected
repository and targeted primary-source searches. Historical priority has not
been certified. The theorem treats constant Clifford currents and ensemble
occupations, not arbitrary varying gauge fields or interacting many-body states.

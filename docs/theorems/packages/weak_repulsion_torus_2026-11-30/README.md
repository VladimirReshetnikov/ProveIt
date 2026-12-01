# Weak repulsion contracts the tube phase

Research memorandum prepared for Vladimir Reshetnikov, November 30, 2026.

## Result

Assuming the complete cubic three-torus isoperimetric theorem in OpenAI's
mathematics repository (family 354), this package proves an unrestricted
global-minimizer classification for sufficiently weak periodic Coulomb
repulsion on each fixed compact volume interval away from zero and one.
The three branches are deformed droplets, straight tubes with deformed
cross-sections, and exactly flat slabs. Two smooth coexistence volumes
separate them.

The normalization is

    F_epsilon(E) = P(E) + epsilon Q(E)
    Q(E) = integral |grad u_E|^2
    -Delta u_E = 1_E - |E|, integral u_E = 0

on the unit torus R^3/Z^3. The coexistence curves satisfy

    v_BC(epsilon) = 4 pi / 81 + alpha_1 epsilon + O(epsilon^2)
    v_CS(epsilon) = 1 / pi    + alpha_2 epsilon + O(epsilon^2)

with rigorously certified coefficients

    alpha_1 =  3.500156492979455126... x 10^(-7)
    alpha_2 = -1.786951667060239664... x 10^(-7).

Consequently, the tube interval contracts from both ends. Exact balls and
circular tubes are not stationary at any positive coupling; the paper proves
their first-order deformation and strictly negative second-order energy
relaxation. Slabs remain exact.

## Read first

- `weak_repulsion_torus.pdf` — the complete paper, including all proofs,
  source assumptions, numerical certificate derivation, and literature comparison.
- `weak_repulsion_torus.tex` — the complete editable LaTeX source.
- `PROOF_STATUS.md` — what is proved, imported, computed, and not claimed.
- `FORMALIZATION.md` — a modular plan for future formal verification; no
  unproved Lean skeleton is passed off as a completed formalization.

## Reproduce the numerical proof

From this directory, run:

```bash
python3 code/certify_constants.py --output data/constants_certificate.json
```

This is the rigorous sign certificate. It requires only Python 3.10 or later.
Every interval endpoint is an integer divided by 2^768; all operations round
outwards. Finite series for pi, exponentials, logarithms, and erfc have
explicit remainder bounds, as do the omitted lattice and product tails.
No floating point arithmetic enters this certificate.

The JSON output includes both Robin constants, all four crossing energies,
the energy gaps, the two transition slopes, the tube-width slope, and the
positive tail bounds. The readable rational bounds are asserted by the code.

## Independent diagnostic and figure

With NumPy, SciPy, and Matplotlib installed:

```bash
python3 code/check_fourier.py --output data/fourier_check.json
python3 code/make_figures.py
```

The first command checks the energy formulas through direct Fourier sums.
Its truncation tails have mathematical bounds, but the partial sums use
ordinary floating point. The script explicitly labels itself as a diagnostic;
it is not the proof of the two signs. The second command draws the source
isoperimetric profile and the infinitesimal transition directions, without
extrapolating to finite coupling.

## Compile the paper

Use a standard LaTeX distribution with the packages named in the preamble:

```bash
latexmk -pdf -interaction=nonstopmode -halt-on-error weak_repulsion_torus.tex
```

Alternatively, run `pdflatex` repeatedly until cross-references stabilize.
The archive includes the generated figure, so rebuilding the PDF does not
require Python or numerical libraries.

## Source and scope

The repository input is pinned to OpenAI/math commit
`3344da59991ed94f9ba711217b29c1d760badfa6`.
`sources/repository_manifest.json` records exact source URLs, the other two
repositories surveyed, and SHA-256 hashes of the retrieved text. The main
proof uses no theorem from anthropics/formal-math or AxiomMath/erh-totally-real.
All three were investigated before selecting the geometric direction.

Classical local-minimality inputs are explicitly credited to
Acerbi–Fusco–Morini and Cristoferi. The bibliography also acknowledges the
recent equal-volume lamellar result of Reggiani. The literature search did
not locate the present pair of signed global transition laws, but this is
not a guarantee of historical priority or a certified assessment of the
result's eventual significance.

The small-coupling threshold exists for each fixed volume interval; no
numerical value for it is proved. The result does not cover arbitrary
coupling, arbitrary periodic cell sizes, or a uniform limit as volume tends
to zero. The new analytic theorem has not been formalized in Lean.

`data/verification_report.json` records the checks actually performed.
`SHA256SUMS` records the hashes of all packaged files other than itself.


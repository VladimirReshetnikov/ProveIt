# Reproducibility artifacts

These scripts accompany the paper on temporal regularity of canonical optimal transport maps.

## Exact geometric checks

Run from the archive root:

`python3 code/verify_geometry.py > verification/exact_checks.json`

The checker uses only the Python standard library. All geometric calculations use `fractions.Fraction`; no floating point is used for the assertions.

It independently clips the source square by rational half-planes and computes polygon areas and first moments. It then checks:

- source cell masses and centroids;
- the general squared distance between two canonical maps;
- the exact two-by-two transport problem for the Wasserstein distance;
- excess cost of a fixed-cap sampler;
- the clipped-strip construction on the exact budget/mismatch frontier;
- the dyadic scales, pulse counts, and stage durations used in the paper.

The current record contains 124 rational block instances and 51 rational frontier instances. The frontier checks verify the construction and its formulas; the paper supplies the proof that no other measurable samplers improve the frontier. Finite checks do not establish the infinite-series assertions or replace the general proof.

The stage parameters are

`a_j = 2^(-2j^2-4)`, `N_j = 2^(3j^2-2j)`,
`h_j = 2^j sqrt(a_j)`, `ell_j = 2^j a_j^(3/2)`.

Thus the stage duration is `2^(-j^2+j-1) + 2^(-j-5)`. The proof gives a total duration at most `67/96` and squared kinetic action below `93/560 < 1/6`.

## Figures

Run:

`python3 code/make_figures.py`

This regenerates PDF and SVG vector figures, together with PNG previews, in `figures/`:

- `source_caps`: the rare-cell geometry and the fixed midpoint sampler;
- `budget_frontier`: the exact excess-cost/mismatch tradeoff;
- `variation_growth`: cumulative theoretical lower bounds from marked pulse endpoints.

The last figure uses the closed-form lower bound
`sum_{j=1}^J 2^((3-p)j^2 - 2j + 1 - 3p)`.
It does not simulate an exponentially large number of pulses.
The bounded curve at `p=3` concerns this displayed lower-bound contribution;
the universal finite cubic-variation result is proved separately.

Figure generation was run with Python 3.12.14, NumPy 2.3.5, and Matplotlib 3.10.8.
The exact checker needs neither NumPy nor Matplotlib.


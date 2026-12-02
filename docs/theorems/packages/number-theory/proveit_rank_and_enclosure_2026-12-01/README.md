# Exact rank spectra and sharp geometric enclosure

Research prepared for Vladimir Reshetnikov, 1 December 2026.

This archive contains two standalone research papers, their complete LaTeX
sources, exact computation programs, recorded checks, and source provenance.
The papers answer two specific follow-up questions in the ProveIt theorem
collection and develop additional consequences. Repository claims are accepted
as requested. Novelty is assessed against that collection and a targeted
literature search; worldwide priority is not certified.

## Start here

| Paper | PDF | Complete source | Main contribution |
|---|---|---|---|
| The sharp regularity threshold for Hilbert–Schmidt ellipsoid enclosure | `papers/sharp_modulus.pdf` | `papers/sharp_modulus.tex` | A necessary and sufficient weighted Dini criterion, exact logarithmic endpoints, sharp cost growth, and intrinsically flat counterexamples in every critical even dimension |
| Exact rank spectra and growth slopes in real multiquadratic extensions | `papers/rank_spectrum.pdf` | `papers/rank_spectrum.tex` | Complete total-rank spectrum, a sharp five-value theorem for all index-two subfields, a polynomial-time histogram algorithm, a dyadic local test, and every possible eventual tower slope |

Both TEX files are standalone: no private source files or external `\input`
dependencies are needed. The geometric paper is 12 pages; the arithmetic paper
is 18 pages. Their proofs are human-readable mathematical arguments. No new
Lean formalization is claimed.

## 1. Sharp geometric enclosure

An ellipsoid in a Hilbert space is Hilbert–Schmidt if its semiaxes have finite
sum of squares. Let the domain dimension be `d = 2m`, and let `omega` bound
the modulus of continuity of the `m`th derivative of a `C^m` map.

For normalized continuous nondecreasing moduli with

```text
omega(0) = 0, omega(1) = 1, omega(t) > 0 for t > 0,
omega(2t) <= D omega(t),  1 < D < 2,
```

the sharp integral is

```text
J(omega) = integral from 0 to 1/2 of omega(t)/(t sqrt(log(e/t))) dt.
```

Every map in this regularity class has an enclosing Hilbert–Schmidt ellipsoid
if and only if `J(omega)` is finite. With derivatives and modulus seminorm
bounded by one, the optimal uniform cost is comparable to `1 + J(omega)`.
The criterion and counterexamples also hold when the displayed doubling
condition is required only at sufficiently small scales.

If the integral diverges, for every positive epsilon the paper constructs a
`C^m` embedding of the cube, epsilon-close to the ordinary inclusion in `C^m`,
with exactly Euclidean induced metric and derivative-modulus seminorm below
epsilon. Every translated Hilbert–Schmidt ellipsoid meets the embedded cube
in zero intrinsic volume. This is an existence statement for a counterexample
at every such modulus, not a claim that every map in that class fails enclosure.

For small `t`, the logarithmic family

```text
omega(t) ~ (log(1/t))^(-alpha) (log log(1/t))^(-beta)
```

has universal enclosure exactly when `alpha > 1/2`, or `alpha = 1/2` and
`beta > 1`. In particular, the endpoint `(alpha,beta) = (1/2,1)` fails.
For the simpler normalized modulus `(log(e/t))^(-alpha)`, the optimal cost
diverges like `1/(alpha - 1/2)` as alpha decreases to `1/2` from above.

The source package proved Dini sufficiency and explicitly asked for the exact
modulus criterion. The present paper answers that question in the stated
doubling class, reproducing the necessary spectral enclosure argument and
proving all extensions. It does not require an unproved new analytic input.

## 2. Arithmetic rank spectra

The arithmetic conclusions concern an elliptic curve `E/Q` over a totally real
multiquadratic extension `K/Q` of degree `D = 2^r`. The crucial hypothesis is
that every rational quadratic-character constituent has matching analytic
and algebraic rank in `{0,1}`. Higher-rank constituents are outside the
classification.

Put `h = floor((r+1)/2)`, for `r >= 3`. If `R = rank E(K)`, the possible
biases `1 - 2R/D` are exactly

```text
{0, +1, -1}
union {+/- 2^(-k): 1 <= k <= h}
union {+/- 3*2^(-k): 2 <= k <= h}.
```

Thus precisely `4h+1` total ranks are possible. For either fixed universal
curve of base rank `c`, all interior values and the endpoint `cD` occur,
leaving `4h` values. The source's accepted realization theorem supplies
infinitely many collectively linearly disjoint fields and full BSD over
every intermediate field.

In degree 1024 the complete list is

```text
0, 128, 256, 320, 384, 416, 448, 464, 480, 496, 512,
528, 544, 560, 576, 608, 640, 704, 768, 896, 1024.
```

The exact common divisor of the possible ranks is
`2^(floor(r/2)-1)`. Certain ranks force the local completion at 2 to have
degree eight; degree 1024 and rank 416 is one example.

For any one such field `K`, its `2^r-1` index-two subfields have at most
**five distinct elliptic-curve ranks**. The bound is sharp in every degree
at least 16. In degree 16, one example has total rank 8 and the following
complete subfield histogram:

| Rank over the degree-eight subfield | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| Number of subfields | 1 | 6 | 5 | 2 | 1 |

The full histogram can be computed from the succinct Boolean local pattern
in polynomial time and space, using at most 584 quadratic Gauss sums on at
most `3r` variables. This does not enumerate the exponentially many subfields.

The paper also classifies all eventual normalized rank-growth slopes in
infinite totally real multiquadratic towers with finitely many nonminimal
constituents. Every allowed slope is realized in a tower with full BSD over
all its finite subfields.

### Arithmetic inputs and classical attribution

The accepted ProveIt rank-pattern theorem reduces the constituent pattern to
`q = Q + ABC` over the two-element field, where `Q` is quadratic and `A,B,C`
are linear. The relevant Boolean normal forms are classical; the paper
explicitly credits Braeken–Borissov–Nikova–Preneel and does not claim a new
coding-theory classification. It provides a self-contained calculation and
develops the arithmetic conclusions.

The arithmetic existence results use the repository's Goldfeld and low-
Selmer-corank full-BSD theorems, inspected in `docs/theorems/web/openai`.
The exact hypotheses, including the distinction between Selmer corank and
Mordell–Weil rank, are recorded in the paper. The algorithms operate on
Boolean coefficients; they do not compute or certify numerical elliptic-curve
ranks. The existence proof does not supply a particular numerical curve
and defining polynomials for a field.

## Reproduce the computations

All code uses only the Python 3 standard library. From this directory:

```bash
python3 code/verify_ranks.py
python3 code/verify_rank_histogram.py
python3 code/verify_enclosure.py
```

The recorded checks are in `evidence/`. They include:

- 8,524,054 exhaustive quadratic and cubic-coset functions through dimension 6;
- 1,350 randomized exact sum and translation comparisons;
- 584 witnesses with prescribed value at zero;
- 256 exhaustive, 96 random, and 8 structural histogram cases;
- two dimension-64 histograms representing `2^64-1` subfields each;
- exact boundary-matching identities for derivative orders 1 through 10;
- exact isotropic Fourier-shell checks in dimensions 2, 4, and 6;
- finite diagnostics for the dyadic energy-tail construction.

Finite checks support the symbolic calculations. The papers prove the
infinite and universal assertions independently.

Useful individual commands:

```bash
python3 code/rank_spectrum.py --spectrum 10
python3 code/rank_spectrum.py --input evidence/rank416_input.json --certificate
python3 code/rank_histogram.py --input evidence/rank416_input.json
```

Inputs use zero-based variable indices. The `forms` entry holds three lists
of indices defining `A,B,C`; repeated terms cancel modulo two. Coefficients
and exact examples are included in `degree1024_witnesses.json`,
`rank416_certificate.json`, and `five_subfield_example.json`.

## Rebuild the PDFs

Use a normal TeX Live or MiKTeX installation with the standard packages
listed in each source. Run `make papers`, or run `pdflatex` twice on each
source from inside `papers/`. No network access is needed once those TeX
packages and fonts are installed.

## Provenance and review

The source snapshot is ProveIt commit
`f603220ecfc81dd603069f155ce79e67bda6a44e`. Exact URLs, Git blob identities,
and content hashes are in `provenance/sources.json`. Source SHA values were
checked against the retrieved UTF-8 text. Public source texts are not
redistributed in this archive.

The archive includes a concise proof-and-validation ledger. Both papers
state precisely what is new relative to the inspected collection, what is
classical, and which external mathematical inputs are accepted. Neither
global publication priority nor a new Lean build is asserted.

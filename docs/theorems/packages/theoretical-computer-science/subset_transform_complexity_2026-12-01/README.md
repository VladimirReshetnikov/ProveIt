# Faster Subset Convolution and Component Polynomials

Research prepared for Vladimir Reshetnikov — December 1, 2026.

## Main result

Accepting the Fourier and triangular-Toeplitz circuit theorems in the requested ProveIt catalog, this package proves an arithmetic-circuit bound

\[
O_\varepsilon\bigl(2^n(n+1)^{3/2+\varepsilon}\bigr)
\]

for every fixed positive epsilon, over **every field**, for disjoint subset convolution, Bell partition transforms and their inverses, complete partition-size profiles, and the **entire chromatic polynomial of an n-vertex graph**. The same bound computes the entire component-count polynomial of a graph with supplied edge weights. It also computes all induced-subgraph values at one supplied parameter.

Compared with the standard `O(n^2 2^n)` arithmetic constructions, the saving is `n^(1/2-epsilon)` for any fixed epsilon below one half. The exponential base remains two.

A companion theorem determines the logarithmic circuit exponent of Boolean-lattice zeta/Möbius transforms and union/intersection convolution: it is **exactly 1/2 in characteristic other than two**. The transform lower bound holds uniformly under arbitrary batching; the zeta bound also survives binary linear feedback, corrections of fixed positive fractional rank, and Zariski border limits.

## Read first

- `subset_transform_complexity.pdf` — complete paper, precise statements, proofs, prior-art attribution, and computational-model boundary.
- `subset_transform_complexity.tex` — editable LaTeX source.
- `verification/proof_audit.md` — independent mathematical audit and scope checks.
- `provenance/source_manifest.json` — pinned URLs, source hashes, and exact imported theorem labels.
- `provenance/novelty_screen.json` — what was checked for overlap and the limits of the novelty assessment.

## What is proved and what is assumed

The only substantive imported results are four explicitly stated parts of *The logarithmic exponent of finite Fourier transforms*, listed in ProveIt web catalog item 379.4:

1. Fast tensor products of invertible triangular Toeplitz matrices.
2. Fast formal univariate polynomial multiplication.
3. The batched Walsh lower bound.
4. Its robust feedback/low-rank version, used only for the robust zeta theorem.

The paper accepts those results as requested. The new reductions and consequences are proved in full. No additional ETH, GRH, or matrix-multiplication hypothesis is introduced.

The ranked-convolution construction is credited to Björklund–Husfeldt–Kaski–Koivisto. The composition/transposition recurrence and whole-chromatic-polynomial application are credited to Elegia's 2021 primary account. The new claim is the improved exponent obtained from the stipulated source, together with the lower-bound transfers. The finite literature screen does not certify worldwide priority.

## Computational scope

These are **formal, division-free arithmetic-circuit bounds**, and field-operation evaluation bounds once the source circuits and their constants are fixed. The implied size constants are uniform across fields. The graph circuit is independent of the input graph: use all potential edges and assign zero weight to missing edges.

This package does not claim the same bound for uniform bit-time circuit construction, arbitrary-precision integer arithmetic, or stable floating-point computation. It does not claim an optimal exponent of 3/2 for disjoint subset convolution; its proved lower bound remains 1/2. The complete polynomial is for one graph, while the simultaneous induced-subgraph theorem gives one value for each induced graph.

All algorithmic upper bounds hold in characteristic two. The normalized squarefree-algebra inverse is actually the identity in characteristic two, so its nontrivial lower bound is explicitly restricted to other characteristics.

## Executable artifacts

`code/subset_algebra.py` contains exact reference implementations of:

- ranked subset convolution, with an optional degree cutoff;
- transpose multiplication by complementing subset addresses;
- Bell transformation and joint inverse-Bell/unit inversion;
- shifted partition kernels and complete reverse profiles;
- graph and hypergraph component polynomials;
- all induced-subgraph Potts evaluations and whole chromatic polynomials.

The reference backend deliberately uses ordinary butterfly transforms and quadratic short polynomial products. **It does not implement the imported faster Fourier/Toeplitz circuits.** It checks the reductions and is not an asymptotic-performance demonstration.

Run the independent and implementation checks with Python 3.10 or newer:

```bash
python3 run_checks.py
```

Only the Python standard library is required. All three checkers pass; the JSON reports are in `verification/`. They compare against direct subset sums, canonical partition enumeration, or explicit edge-subset enumeration over integers, rationals, and several small finite fields.

Example:

```python
import sys
sys.path.insert(0, "code")
from subset_algebra import chromatic_polynomial
print(chromatic_polynomial(4, [(0, 1), (1, 2), (2, 3), (0, 3)]))
```

Alternatively, run the included demonstration:

```bash
python3 code/subset_algebra.py
```

The demonstration prints `[0, -3, 6, -4, 1]`, the ascending coefficients of the four-cycle's chromatic polynomial.

## Rebuild the PDF

With TeX Live and the standard packages used in the preamble installed:

```bash
python3 build.py
```

The script performs three passes. If the installed LaTeX sources exist but their format cache is missing, it creates a local disposable format in `.build/`; it makes no system-wide changes and requires no network download. A conventional full installation can also run `pdflatex` twice directly on the source.

## File map

| Location | Contents |
| --- | --- |
| Paper `.tex` / `.pdf` | Complete mathematical deliverable |
| `code/` | Exact reference algorithms and backend explanation |
| `verification/` | Three checkers, recorded results, proof and layout audits |
| `provenance/` | Pinned sources and targeted novelty screen |
| `build.py` | Reproducible PDF build |
| `run_checks.py` | Runs all exact finite checks |
| `SHA256SUMS` | Integrity hashes of the delivered files |

No formal proof-assistant certification is claimed. The proofs, independent audits, and exact finite checks have distinct roles and are labeled accordingly.

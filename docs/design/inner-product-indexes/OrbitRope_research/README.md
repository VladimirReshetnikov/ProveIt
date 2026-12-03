# OrbitRope / OrbitPatch

**Research manuscript — 3 December 2026**

This package gives a conditional data-structure result using the catalogued Alman–Vassilevska Williams thin-product entry oracle (AF-F14 and AF-F16). The new reductions are proved in `paper.tex`.

## Results

- Shared relative-dihedral atlas for exact numerical products of arbitrary cyclic, shifted and reversed dictionary fragments. Over a polynomial-magnitude residue ring, with `N >= D^18`, `O(N^2 D^1.5)` deterministic preprocessing and words suffice for `O(D^0.434)` per-fragment queries. Full cyclic correlations need only `O(N^2 D^0.934)` preprocessing and words at the same query exponent.
- OrbitRope uses immutable AVL cores and composable views, with worst-case logarithmic edits, arbitrary-offset cross-version copies, reversals and rotations. General correlation cost is refinement-sensitive. Keeping all `T` returned handles adds `O(T log D)` words for length-D versions.
- OrbitPatch uses a physical-coordinate anchor and marked singleton exceptions. Whole rotations/reversals/affine actions cost `O(1)`; point assignment costs `O(log D)`. Full queries cost `O(D^0.434 + k + log D)`, where k is the total number of touched positions in the two histories.
- A bounded-length Hamming-distance oracle for two ordinary texts of length at most L: with `D <= L^(1/19)`, preprocessing `O(L^2 / D^0.5)` and query `O(D^0.434)` for substrings of length at most D, including across block boundaries. For balanced input lengths, the published CPM 2026 oracle gives the bound `soft-O(L^2 / D^0.434)` at that query exponent. The comparison is between upper bounds, not a universal optimality result.

## Contents

- `paper.tex`, `paper.pdf`: complete manuscript and compiled PDF.
- `orbitrope.py`: exact reference implementation, including long ropes and the sparse specialization.
- `test_orbitrope.py`, `test_results.txt`: executable tests and recorded output. 430,248 grouped differential/exhaustive checks, plus invariants and counting probes.
- `verify_exponents.py`, `exponent_results.txt`: rational interval certificate for the parameter choice in AF-F16.
- `sources.md`: reviewed sources, provenance, comparison and novelty scope.
- `Makefile`, `SHA256SUMS`: build and integrity checks.

## Reproduce

Use Python 3.10+ (standard library only) and TeX Live with pdfLaTeX and common AMS/Latin Modern packages:

```sh
python3 verify_exponents.py
python3 test_orbitrope.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Run `sha256sum -c SHA256SUMS` **before rebuilding** to verify the delivered bytes; a regenerated PDF may have different metadata. `make check` runs the tests without modifying recorded outputs; `make paper.pdf` builds the PDF if needed.

## Scope

The explicit and scanning-prefix backends in the reference code are correctness substitutes, not implementations or benchmarks of the imported fast oracle. The paper's fast bounds use the catalogued theorem as a premise, per the research request. The exponent certificate uses exact rational arithmetic; the structural proof is not formalized in Lean. The data structure is a research candidate; no general best-known or historical-priority claim is made. The thinness requirement is severe and the fine atlas may be large. The sparse bound counts touched, not necessarily nonzero, coordinates. Arbitrary fragmentation can give linear queries. The dictionary is fixed, and the fast bounded-length Hamming corollary does not claim a better bound on unrestricted long substring queries.

No changes were made to either GitHub repository.

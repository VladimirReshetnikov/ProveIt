# An unbounded gap beyond non-crossing tensor spectra

Research note, December 1, 2026. The main deliverable is `paper.pdf` (11 pages); the complete LaTeX manuscript, including both diagrams, is `paper.tex`.

## Main result

On a grid of `N = k^d` parties, where `k = 2 ceil(sqrt(d)/2)`, construct a direct sum S of short perfect-matching tensors and an antipodal matching tensor T, with wire dimension `q = 2^d`.

- Every compatible family of cuts is simultaneously saturated by some one summand of S. All flattening rank inequalities and all spectral inequalities whose wire metrics are nonnegative sums of compatible cut metrics hold in the direction S -> T.
- On merging the parties into any partition of at most three superparties, an exact one-copy restriction S -> T exists.
- Unconditionally, S^(tensor 2k) restricts to T by parallel adjacent-swap routing.
- Assuming the supplied Euclidean-price theorem, even with arbitrary exactly returned catalysts and subexponential diagonal assistance, the asymptotic copies of S per copy of T are at least `sqrt(d) / (4 (1 + sqrt(2 ln 6) + 2 log2 3 + 1))`. Hence the actual amortized exact conversion cost is Theta(sqrt(log N / log log N)) along these party counts.

The construction is finite and explicit but potentially exponential in the number of parties. No claim is made about arbitrary crossing-cut quantum functionals, arbitrary approximate physical protocols, or the exact leading coefficient. The non-crossing upper quantum functional interpretation over C also uses Vrana--Zuiddam, arXiv:2611.34664v1, Theorem 6.8 and Corollary 6.15. The imported Euclidean-price theorem is assumed correct as requested, not independently certified. The paper supplies the additional proofs; no Lean formalization or external expert review is included. Global priority is not established.

## Reproduction

The included verifier requires only Python 3:

```sh
python3 code/verify.py
```

It checks all 54 valid three-color assignments on four vertices, all 4,830 valid assignments on eight vertices, 400 sampled assignments each on 16 and 64 vertices, all 3 and 10,395 maximal compatible-cut trees on four and eight vertices respectively, five parallel-routing instances (up to 1,296 parties), and 14,217 three-superparty degree-dominance cases. The assignment algorithm is also checked against exhaustive permutations in the small cases. Geometric length comparisons use floating point; the matching/cut/routing checks are integer or exact combinatorial checks. The tests do not independently establish the imported spectral theorem or the infinite asymptotic result.

Recorded output: `verification/summary.json` and `verification/run.txt`.

To rebuild the PDF with a standard TeX Live installation:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
```

The manuscript is self-contained apart from normal LaTeX packages, with no external figures or bibliography files required. For file integrity, run `sha256sum -c SHA256SUMS.txt` before rerunning the verifier or rebuilding the PDF.

## Contents

- `paper.tex`, `paper.pdf`: theorem statements, proofs, examples, scope, further research questions, and references.
- `code/verify.py`: deterministic small-case assignment, compatible-cut, routing and coarsening checks.
- `verification/summary.json`, `verification/run.txt`: recorded verification output.
- `provenance/sources.md`: sources and dependency boundary.
- `SHA256SUMS.txt`: hashes of the packaged files (except itself).

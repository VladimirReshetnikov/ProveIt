# Approximate counting of optimal quota-constrained graph factors

Research packet, 2026-12-01.

## Contents

- `quota_factors.tex` — complete LaTeX manuscript with theorem statements, mathematical proofs, limitations, and references.
- `quota_factors.pdf` — compiled 11-page manuscript.
- `verify_reduction.py` — standalone Python 3 exact-arithmetic tests and reference implementations of the factor-to-matching lift, binary integer-weight gadgets, and a matching dual-certificate consumer.
- `verification.txt` — recorded output of the tests.
- `SHA256SUMS` — integrity hashes for the above files and this README.

## Main result

Assuming OpenAI Math family 113 (FPRAS for counting perfect matchings in arbitrary simple undirected graphs), the manuscript proves an FPRAS and polynomial-time approximate weighted sampler for graph factors where each vertex has a window of three consecutive degrees, with any subset allowed, and a partition or laminar family prescribes exact counts of vertices attaining the middle state. Arbitrary binary-encoded nonnegative rational activities and signed integer additive costs are supported, including the weighted count and sampling law restricted to minimum-cost factors. One partition is tractable for feasibility; two overlapping partitions already give NP-complete feasibility on a matching host. Path-and-cycle packings with exact endpoint counts are a special case.

The proof uses exact factorial normalization, a logarithmic-size binary path gadget, and a polynomial-bit objective compression derived from a classical matching dual certificate. It relies on the upstream FPRAS under the user's assumption; the result is not independently established as a new published breakthrough. The other three repositories were surveyed to select the direction and check for overlap, not imported as mathematical dependencies.

## Reproduce

```sh
python3 verify_reduction.py
pdflatex -interaction=nonstopmode -halt-on-error quota_factors.tex
pdflatex -interaction=nonstopmode -halt-on-error quota_factors.tex
```

Python tests use only the standard library. They enumerate small instances exactly; they are not an implementation or empirical benchmark of the imported FPRAS and do not constitute formal verification. The `penalty_from_certificate` helper verifies a supplied exact certificate; obtaining the certificate in polynomial time requires a classical exact weighted blossom implementation as stated in the manuscript. The paper gives a complete mathematical reduction conditional on the upstream theorem, not an executable implementation of that theorem.

## Primary source

- OpenAI Math, family 113: https://github.com/openai/math/blob/main/lean/docs/113.md
- Manuscript TeX source: https://github.com/openai/math/blob/main/preprints/A-Fully-Polynomial-Randomized-Approximation-Scheme-for-Perfect-Matchings-in-General-Graphs-September-23-2026/build/main.tex

The other surveyed repositories and classical references are linked in the paper. No repository was modified.

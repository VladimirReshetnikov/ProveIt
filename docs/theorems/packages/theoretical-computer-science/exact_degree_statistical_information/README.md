# Exact degree versus statistical information

Research note, 1 December 2026. This delivery extends OpenAI mathematics family 192 and the ProveIt `coin_degree_research` package. The note is self-contained apart from the explicitly identified upstream existence theorem for the strict asymptotic exponent.

## Contents

- `paper.tex`: complete LaTeX source.
- `paper.pdf`: compiled research paper (10 pages).
- `checks.py`: standard-library Python 3.9+ exact verification of the 20-bit partition, the fixed-horizon obstruction, and restricted singleton-selector optimization.
- `checks.txt`: actual output of the verification program.
- `sources.md`: source links, inspected material, and dependency distinctions.
- `Makefile`: reproducible checks and PDF build.

## Main results and limits

1. Unconditional explicit family of finite partitions on b(b+1) signs with exact cell degree b², fair-coin Fisher information strictly greater than b², and a binary cell whose law needs all b(b+1) tosses under any fixed simulation cap. At b=4, the exact information is 16+9/34816. The same law needs strictly more than 16 tosses in expectation at the fair coin even with randomized variable-length simulation. It is a partition witness, not a claimed 20-variable one-bit Gopalan–Servedio counterexample.
2. Under the reported family-192 theorem, uniform estimation of unknown signed bias has the same optimal exact-degree exponent as known-magnitude testing, with no logarithmic loss at a fixed gate exponent. This answers further question 4 of the existing coin-degree report. The proof also treats fixed independent output noise on primitive supergates with a noiseless numeric readout.
3. Under the same assumption, superlinear expected fair-coin lower bounds for exact and constant-error approximate sequential law simulation. These are sample lower bounds, not gate-computation lower bounds.

The finite witness is mathematically derived and exactly checked. The optional restricted optimality enumeration exhausts 26,829 target-set/selector pairs in the equal-block singleton-target family through 20 input bits; it is not a global minimum over all Boolean partitions. The asymptotic proofs are human-readable and have not been formalized in Lean. No numerical value for the gate exponent or bibliographic priority has been established.

## Reproduction

Run `make` with Python 3.9 or later and pdfLaTeX (AMS, lmodern, microtype, booktabs, geometry, hyperref). Alternatively:

```sh
python3 checks.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

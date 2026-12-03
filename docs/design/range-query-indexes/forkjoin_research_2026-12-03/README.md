# ForkJoin — Compressed Range Joins and Persistent Pair Selection

Research manuscript, 3 December 2026.

## Contents

- `paper.pdf`: compiled 11-page paper.
- `paper.tex`: complete LaTeX source (including bibliography).
- `forkjoin.py`: executable Python reference specification; implements weighted range equality and dominance, optionally constrained by position order, fully persistent point replacement, count, selection, sampling, and a joint-version checkpoint variant.
- `verify.py`: deterministic differential and exhaustive test suite, including branching and promotion-charge checks.
- `verification.txt`: output from the executed tests.

## Reproduction

Requires Python 3.10+ (standard library only). Run `python verify.py` from this directory. Compile the paper with `pdflatex paper.tex` twice, using a standard TeX Live installation with the packages named in the preamble.

## Scope and assumptions

The main static result imports AF-F14 from the ProveIt web theorem catalog. AF-F12 gives a wider regime with an unspecified positive polynomial saving. The reference implementation supplies two **semantic substitutes** for the fast compressed oracle: `DotOracle` and `DenseOracle`. Consequently the tests validate the construction and its persistent correction logic, not the conditional oracle speed or space bound. The paper includes proofs, but no formal Lean verification of this new construction.

The concrete improvement is against the explicit block-pair table architecture of Duraj et al. (SODA 2020), not a universal lower bound or a claim of optimality among all possible range-query data structures. The fully persistent cross-version bound is sensitive to the number of net-changed positions inside the requested intervals. The checkpoint variant gives a uniform query bound for a joint-version interface, with expensive amortized updates and no uniform guarantee across independent checkpoints. This design supports fixed-length sequences and point replacements; it does not promise arbitrary sequence splicing or authentication.

No repository changes were made.

# AnchorTensor

Research paper, December 3, 2026. The data structure maintains online branching histories of signed integer vectors and answers exact multiway coordinatewise-product sums of up to a fixed arity `r >= 3`.

## Main result

For `D` coordinates, `N` edits, `h = ceil(D^0.437)`, and `N >= (h+1)D^18`, the AF-F14-based construction has the following bounds for arity 3 (soft-O hides polylogarithms):

| Operation/resource | Complexity |
|---|---|
| Create | O(D) |
| Retain old handle | O(1) |
| Point read | O(log D) worst case |
| Point assignment from any retained version | soft-O(N^2 / D^1.374) amortized |
| Three-way correlation / Boolean contingency count | soft-O(D^0.437) worst case |
| Retained words | soft-O(D + N + N^3 / D^1.374) |

The AF-F16 choice `c=107/5, theta=57/500` sharpens the denominator 1.374 to 1.378. Another certified choice lowers the padding floor to D^10, at denominator 1.327. These improvements assume the catalogued static results as requested. The structural proofs are separate.

For comparison, explicit checkpoint tabulation at the same spacing must write and retain Theta((N/h)^3) answers on a long path. This is a polynomial saving against that explicit representation, not a general lower bound for all persistent data structures. The large-space and amortized-update regime is deliberately specialized; the huge padding floor makes the theoretical result unsuitable for small-scale implementation as-is. The arity-2 BranchGram frontier problem is not solved here.

## Contents

- `paper.tex`, `paper.pdf`: complete manuscript, statements, proofs, comparisons, certified parameter refinements, and open questions.
- `anchortensor.py`: executable semantic reference with path copying, midpoint promotion, colex-ranked slice directory, exact correction, and Boolean contingency.
- `verify.py`, `verification.txt`, `counts.json`: deterministic exhaustive and randomized verification, including 399 histories and 199,769 scalar/point checks.
- `exponents.py`, `exponents.txt`: exact rational interval certificates for AF-F16 choices and exponent arithmetic.
- `sources.md`: inspected sources, proof-status and novelty boundaries.
- `Makefile`: reproduce tests and PDF.

## Reproduce

Python 3.10+ (standard library only), pdfLaTeX and standard TeX Live packages:

```sh
python3 verify.py
python3 exponents.py
make pdf
```

Example:

```python
from anchortensor import AnchorTensor
x = AnchorTensor([1, 0, 1, 0], h=1, arity=3)
a = x.set(0, 1, 1)
b = x.set(0, 3, 1)
c = x.set(a, 2, 0)
assert x.moment(a, b, c) == 1
assert x.contingency([a, b, c], [1, 0, 1]) == 1
```

`ScanOracle` and `DenseOracle` are exact substitutes only; they do not realize AF-F14 or AF-F16's time/space/query combination. The padding floor in Python is small for testing. The reference does not implement the asymptotically fast kernel, and the tests are not benchmarks or a Lean formalization. No repository was modified.

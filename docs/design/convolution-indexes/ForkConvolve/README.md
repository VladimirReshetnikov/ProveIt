# ForkConvolve

Research package, 3 December 2026. Read `paper.pdf` for the mathematical results and `paper.tex` for editable source. The group-specific odd-characteristic and Fourier improvements use the accepted source claims, as requested. The compiler and explicit characteristic-two backend have independent proofs.

## Main bounds

Let N be group order, T static convolution work, U number of retained updates, and b the checkpoint parameter. The cross-version API answers arbitrary ordered pairs of versions and arbitrary shifts in O(b) worst-case time, with O(log(U+2) + T/b + UT/b^2) globally amortized additive updates and O(U + N(1+U/b)^2 + T) space. The paired API instead supports O(log(U+2)+T/b) amortized updates; its real-time variant has O(b+T/b+log(U+2)) worst-case updates, at a larger space cost.

For extraspecial 2-groups at U=N, the accepted square MM bound yields balanced cross-version exponent 17/24 and paired exponent 9/16, with arbitrary fixed positive slack. The explicit characteristic-two backend yields 2/3 and 1/2 up to polylogarithms. These are upper bounds, not lower bounds on other dynamic structures. At a fixed query exponent 3/4 and retained-space exponent 3/2, the odd-characteristic cross-version additive update exponent improves from 0.6856695 (historical 2025 MM backend) to 5/8.

## Files

- `paper.tex`, `paper.pdf`: proofs, complexity comparisons, assumptions, references, and research questions.
- `forkconvolve.py`: exact reference for both APIs, AVL mark index, two paired schedulers; elementary convolution backend.
- `backends.py`: independent extraspecial convolution backends (Walsh plus classical matrix multiply; characteristic-two subset convolution).
- `verify.py`, `verification.txt`, `counts.json`: seeded differential tests, exhaustive branching histories, independent backend checks.
- `sources.md`: source URLs and SHA ledger; scope/novelty boundary.
- `Makefile`, `SHA256SUMS`: reproducibility and integrity.

## Reproduce

Python 3.10+ (standard library only), and a standard LaTeX distribution.

```
python3 verify.py
make pdf
sha256sum -c SHA256SUMS  # check before rebuilding or rerunning tests
```

Example (cyclic group of order 8, arithmetic modulo 101):

```python
from forkconvolve import Cyclic, CrossFork
index = CrossFork(Cyclic(8), [0]*8, p=101, B=2)
v = index.add(0, 2, 7)
w = index.add(0, 5, 3)  # fork the root, not v
assert index.query(v, w, 7) == 21
assert index.query(v, w, 0) == 0
assert index.get(0, 2) == 0
```

Use `PairFork(group, A, C, p=101, B=2, realtime=True)` for the real-time paired variant; `add(parent,side,index,delta)` edits one operand and `query(version,h)` returns one coefficient. All handles remain valid. The reference assumes sequential operations. The code's Python containers are not strict real-time RAM primitives; its query uses an AVL lookup, adding O(log U), and its assignment scans the residual. The theoretical paper explains how direct parent walks and an optional persistent coordinate tree remove these overheads for the relevant bounds. The schoolbook backend does not demonstrate the conditional asymptotic speedup empirically. No Lean proof, production port or independent global novelty certification is supplied.

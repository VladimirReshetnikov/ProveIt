# Sparse-Bridge Range Gram Indexes (SBRG)

Research delivery, 3 December 2026. The 13-page paper develops a fully persistent fixed-length integer-vector arena with exact cross-version interval inner products, squared distances, and cumulative distance-mass selection. On bit vectors the latter operations give Hamming rank and k-th mismatch selection.

## Main result

For padded dimension `D` a power of two, `h=b=2^floor(log2(D)/2)`, capacity `N` including the root, and `L=1+floor((N-1)/h) >= D^18`, assume the static thin-product word-RAM oracle AF-F14 of the ProveIt web catalog (Alman–Vassilevska Williams, Corollary 26). Then:

| Operation or resource | Bound |
|---|---|
| Initialization | O(D) |
| Point read | O(log D), worst case |
| Range inner product, squared distance, and mismatch/mass selection | O(sqrt(D)), worst case |
| Point assignment from any retained version | O(N/sqrt(D)), globally amortized |
| Retained and peak rebuild space | O(N^2/D^0.5315) words |

The explicit-table range landmark architecture uses Theta(N^2/D^0.5) worst-case space at the same query and amortized assignment bounds. At the new space scale, optimizing its two scan parameters gives exponent 0.5105 rather than 0.5 for queries. This comparison concerns the specified explicit-table architecture, not a lower bound for arbitrary data structures. The polynomial query improvement over direct persistent-vector scanning comes with a large space and update-time tradeoff.

## Files

- `paper.tex`, `paper.pdf`: complete paper, proofs, comparative analysis, diagrams, references.
- `sbrg.py`: exact Python reference for both bridge representations and two transparent static oracle substitutes (`scan`, `table`).
- `test_sbrg.py`, `test_results.txt`: reproducible differential and invariant checks. Both bridge representations were tested; 176,694 differential cases passed.
- `exponents.py`, `exponent_results.txt`: exact rational exponent arithmetic.
- `sources.md`: source and scope ledger.
- `SHA256SUMS`: checksums of delivery files.

## Reproduce

Python 3.10+; no dependencies beyond the standard library.

```sh
python test_sbrg.py
python exponents.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS   # check against original archive before rebuilding
```

A small example:

```python
from sbrg import SBRG
s = SBRG([0,1,0,1], h=2, block=2, freeze_after=2,
         capacity=100, oracle='table', bridge='block')
u = s.set(0,0,1)
v = s.set(0,3,0)
assert s.distance2(u,v,0,4) == 2
assert s.select(u,v,0,4,2) == 3
assert s.inner(u,v,0,4) == 1
```

The prototype does not implement or validate the imported AF-F14 oracle; small forced epochs make the dynamic reductions testable without the very large theoretical dimensional regime. Python dictionary/sorting costs do not certify the paper's word-RAM asymptotics. The paper describes deterministic scratch arrays and radix sorting for the theoretical structure. Updates are amortized across the entire version tree, not worst case. The new design is a research proposal rather than an existing production-ready Durable7 port or a certified global record. No repository changes were made.

# Versioned Range Join Index (VRJI)

Research delivery dated 3 December 2026. Start with `paper.pdf` (15 pages).

VRJI maintains a fully persistent fixed-length array of weighted keys. A query
aggregates a bilinear-feature kernel over all pairs of records in two arbitrary
intervals of any two versions (including two unrelated branches). Equality,
strict order and absolute difference are implemented, and the proof covers
explicit sparse bilinear feature maps.

## Main guarantees

- Initialization and retained base space: soft-O(n) and soft-O(n+T), respectively.
  Point assignments from any version take polylogarithmic worst-case time and
  new space. A fork is an O(1) handle alias.
- An individual join has a fallback of soft-O(1+min(D, |I|, |J|)).
- Given a batch of q queries and a selected-version ordering of total exact
  Hamming variation L, deterministic time is O_epsilon((n+L+q)^(18/13+epsilon)
  polylog H), assuming the catalogued OpenAI 107.1 matrix multiplication bound.
  A preorder of selected version handles is obtained without traversing the
  history, and L is at most twice the size of their connecting subtree. The
  exact net differences may be much smaller. No entire history replay is needed.
- A dense frozen prefix-pair table with B=A(1+ceil(n/b)) rows has O(B^2)
  retained space and is constructed by a single selected-snapshot batch. Its
  adaptive online query scale is soft-O(b+k+1), with a fallback, where k is the
  number of net changed records inside the two query intervals relative to the
  specified anchors. Ordinary edits do not rebuild the table.
- For B >= D^18 and b <= D, the catalogued AF-F14 thin product oracle permits
  compressed preprocessing and space soft-O(B^2/D^0.063). Choosing
  b=ceil(D^0.437) gives adaptive query scale soft-O(D^0.437+k) and space
  soft-O(A^2 n^2/D^0.937) in the nontrivial scale regime. Compared with a
  full sampled-prefix table, that is a D^0.063 space saving at the same query
  scale or a D^0.0315 query-scale saving at the same space, for small net changes.

The throughput result assumes that all requests in one batch are supplied
before its answers are required; it is not a single-query online latency
result. The online frozen index uses explicitly supplied anchor handles and is
not a continuously rebuilt index over all versions. The numerical exponents
are conditional on the assumed catalog results. The improvement claims are
relative to specified baselines, not a proof of optimality or publication
priority. No GitHub files have been modified.

## Files

- `paper.tex`, `paper.pdf`: manuscript with complete new reductions, exact model,
  proofs, complexity comparisons, and references.
- `reference.py`: exact executable model. Includes canonical persistent content
  tree, persistent feature maps, version ordering, selected-snapshot compiler,
  heavy/light sparse masked product, and dense and mock compressed frozen anchors.
- `verify.py`, `verification.txt`: deterministic randomized regression checks and
  recorded results. Python standard library only (Python 3.10+).
- `SOURCES.md`: inspected source record and novelty boundaries.
- `Makefile`, `BUILD.txt`, `SHA256SUMS`: reproduction and integrity.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

The reference uses ordinary Python dictionaries instead of balanced deterministic
maps, a naive dense heavy kernel instead of the assumed asymptotic multiplication
algorithm, and exact sparse dot products to simulate AF-F14. It does not implement
or benchmark the upstream asymptotic kernels. The human-readable proofs are not
Lean-formalized and have not been peer reviewed.

## Tiny example

```python
from reference import Kernel, VRJI, DenseFrozen
S = VRJI([(1, 1), (2, 1), (1, 1), (3, 1)], Kernel(4, 'eq'))
v = S.set(0, 1, (1, 1))
q = (v, 0, 3, 0, 0, 4)
assert S.single(q) == 6
assert S.batch([q])[0] == [6]
F = DenseFrozen(S, [0], 2)
assert F.near(q, 0, 0) == 6
```

All ranges are zero-based and half-open. `set` returns a new version ID, leaving
previous versions available. The weight-zero record convention is useful for
inactive fixed slots; rank-shifting insertions and merges are not supported.

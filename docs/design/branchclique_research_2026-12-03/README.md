# BranchClique

**Worst-case fully persistent four-clique counting and the complete induced four-vertex census** — research manuscript, December 3, 2026.

## Main result

On a fixed n-vertex universe, accept a single undirected edge assignment from **any** retained version; preserve every historical version; return the exact four-clique count in constant time. A potential-edge query returns the weighted contribution of the other five edges, regardless of whether the queried edge is present.

Assuming the ProveIt catalog's rectangular matrix multiplication bound `omega(2,1,1) <= 25/8` and square bound `omega <= 9/4` over Q, the paper proves, for each fixed epsilon > 0:

| Operation | Bound |
|---|---|
| General-graph preprocessing | O_epsilon(n^(25/8+epsilon)) |
| Symbolic empty initialization | O(n) |
| Edge assignment | O_epsilon(n^(25/16+epsilon)) worst case |
| Potential-edge query | soft-O(n^(25/16)) worst case |
| Count, fork, full induced four-vertex census | O(1) |
| Retained + working space (T accepted updates) | O(n^3 + T n^(23/16)); O(n + T n^(23/16)) for empty root |

The same construction using Strassen's algorithm alone has worst-case update exponent `(1+log_2(7))/2 = 1.903677...`, without the recent catalog claims. The catalog-dependent bound improves the published O(m) dense-graph update benchmark (m = Theta(n^2)); it is not a claim of sparse-graph dominance or literature-wide optimality.

The new ingredients are a common-neighbor quadratic expansion, endpoint-sensitive checkpoint selection, and a weighted real-time midpoint scheduler that counts *all* pending and completed checkpoint jobs using disjoint charges. Only three job chunks are advanced on any edit. The scheduler handles arbitrary branch replay without predicting future edits.

The signed weighted variant accepts polynomially bounded integer weights. Binary graphs additionally support all eleven induced and non-induced spanning four-vertex pattern counts in constant time. Full mathematical proofs appear in `paper.tex` / `paper.pdf`. See `sources.md` for inspected repository paths and prior art; see `proof-audit.md` for the main scope and proof checks.

## Reproduce

Python 3.10+ and a conventional TeX Live installation are sufficient; no third-party Python packages or network access are required.

```sh
python3 verify.py
python3 verify_census.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS
```

The hash manifest is for the delivered bytes, so check it **before** rebuilding the PDF. Rebuilding can change PDF metadata. The generated JSON verification logs can be reproduced with `make check`.

### Usage

```python
from branchclique import BranchClique
from itertools import combinations
s = BranchClique(n=5, b=4, k=2)
v = 0
for u, w in combinations(range(4), 2):
    v = s.assign(v, u, w, 1)
assert s.count(v) == 1
w = s.assign(v, 0, 1, 0)
assert s.count(w) == 0
assert s.count(v) == 1  # historical snapshot remains intact
assert s.potential(w, 0, 1) == 1  # adding this edge would restore a clique
```

`Census(n,b,k)` from `census.py` exposes `toggle(version,u,v)`, `induced(version)` and `noninduced(version)` for binary graphs with n >= 4. Both report dictionaries keyed by the eleven pattern names.

## Files

- `paper.tex`, `paper.pdf` — complete paper (12 pages).
- `branchclique.py` — exact path-copied adjacency, resumable checkpoint scheduler, and correction formula.
- `census.py` — persistent auxiliary statistics and incidence inversion.
- `verify.py`, `verify_census.py` — differential and adversarial checks.
- `verification.json`, `census-verification.json` — recorded test results.
- `sources.md`, `proof-audit.md`, `Makefile`, `SHA256SUMS` — provenance and reproducibility.

The implementation uses a classical resumable table-building kernel, ordinary Python allocation, and audit-only charge ledgers. It is **not** an implementation or benchmark of the claimed fast matrix multiplication algorithms or of strict worst-case Python allocation. The paper provides the fixed rational bilinear recursion argument needed for the word-RAM theorem. No formal proof-assistant certification or integration into Durable7 is claimed.

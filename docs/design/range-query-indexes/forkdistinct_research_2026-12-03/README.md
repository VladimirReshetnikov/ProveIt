# ForkDistinct — fully persistent frequency-threshold range intersections

Research package, 3 December 2026. Start with `paper.pdf` (13 pages).

ForkDistinct counts common distinct keys between two independently selected ranges of arbitrary historical versions. It also supports independent minimum frequencies, frequency bands, restricted key intervals, rank/select, set similarity and clipped multiset intersection. All versions may be branched from online.

Let `N = 2+n+U` count initial array length plus assignment budget; the main bounds below use a fixed frequency cap. The paper also tracks explicit cap dependence.

| Mode | Point assignment | Intersection count | Peak words |
|---|---:|---:|---:|
| Unconditional online | soft-O(N^1/2) amortized | soft-O(N^1/2) worst case | soft-O(N) |
| Elementary real-time | soft-O(N^2/3) worst case | soft-O(N^2/3) worst case | soft-O(N) |
| Square exponent 9/4 | O_eps(N^(13/21+eps)) worst case | same | soft-O(N) |
| Exact rectangular exponent | O_eps(N^((5+2sqrt(11))/19+eps)) worst case | same | soft-O(N) |

Balanced bulk import: O_eps(N^(21/16+eps)) time with near-linear peak space under the catalogued square or rectangular exponent; O_eps(N^((13-sqrt(7))/8+eps)) time with higher temporary workspace under the full rectangular exponent.

## Files

- `paper.tex` and `paper.pdf` — manuscript and compiled PDF, including proofs, model, comparisons and limitations.
- `reference.py` — executable specification: actual path-copy maps, predecessor deltas, balanced editable Euler tape, canonical cells, Gram cache, sparse static split and delayed publication.
- `verify.py`, `test_log.txt` — executed differential/invariant checks.
- `check_exponents.py`, `exponent_log.txt` — executed exact rational checks of balances.
- `SOURCES.md` — inspected paths, blob IDs, prior-work boundary and premises.
- `Makefile` — reproduce tests and PDF.
- `SHA256SUMS` — integrity hashes of the payload.

## Reproduce

Python 3.10+ standard library; TeX Live or compatible standard LaTeX installation.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
python3 check_exponents.py
make pdf
```

The prototype uses Python dictionaries, ordinary exact integer multiplication, and synchronous builds with delayed publication. The written proof establishes the algorithmic bounds, including the time-sliced variant. The prototype does not implement the imported fast matrix multiplication kernel or actual instruction-quota scheduler and does not benchmark asymptotic performance. The assumptions are adopted from the supplied theorem catalog; novelty priority and Lean verification are not asserted. No GitHub files were modified.

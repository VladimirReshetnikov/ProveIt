# Fully persistent Landmark Gram Index (LGI)

Research package, 3 December 2026. The numerical asymptotic improvements assume the catalogued Anthropic thin-matrix-product theorem AF-F14 (and AF-F12 for the general exponent tradeoff). The compiler, correctness proof, disjoint charging argument, and restricted explicit-table comparison are independent of that assumption.

## Main theorem

Maintain integer vectors of fixed dimension `D` in an online branching version tree of at most `N` vertices. Each point assignment can fork **any** old version; cross-version queries can be arbitrarily adaptive. Let `h=ceil(D^0.437)` and `L=1+floor((N-1)/h) >= D^18`. Integers have polynomially bounded magnitude.

| Operation / resource | Bound |
|---|---:|
| Create | O(D) |
| Retain/fork handle | O(1) |
| Get coordinate | O(log D) worst-case |
| Norm squared | O(1) |
| Inner product / squared distance | O(D^0.437) worst-case |
| Point assignment | O(N/D^0.437) globally amortized |
| Retained space | O(N²/D^0.937) |
| Bulk build from complete version tree | O(N²/D^0.937) |

The construction saves a factor D^0.063 in bulk-build time and space over explicit raw-residual landmark-pair tables at matched query time. At matched space and a common update upper-bound budget, its worst-case query bound improves on that comparison model by D^0.0315. A direct application of AF-F14 to all historical vectors has the larger stated O(N²/D^0.063) preprocessing bound, a factor D^0.874. These comparisons are not a universal lower bound or a claim of established global priority.

## Files

- `paper.tex`, `paper.pdf` — complete 13-page research paper, proofs, comparisons, batch and generalized oracle results, limitations, references, and further questions.
- `landmark_gram.py` — exact reference compiler; immutable path-copied nodes, retroactive landmark selection, incremental bridge rows, freeze mechanism, scratch residual queries, and batch append.
- `verify.py` — deterministic differential tests and exhaustive small-tree enumeration.
- `verification.txt` and `counts.json` — recorded successful test run and operation counts.
- `sources.md` — source paths, content SHAs, related-work boundary and proof status.
- `Makefile` — reproduction commands.

## Reproduction

Python 3.10+ (standard library only), LaTeX with `latexmk`, `pdflatex`, `lmodern`, and standard math and table packages:

```sh
python3 verify.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Or run `make all`. Example:

```python
from landmark_gram import LandmarkGram, ScanOracle

arena = LandmarkGram([1, 2, 3, 4], capacity=100, h=2,
                     freeze_every=3, oracle=ScanOracle)
a = arena.set(0, 0, 10)
b = arena.set(0, 3, -5)   # fork the original root
assert arena.inner(a, b) == 3
assert arena.get(0, 0) == 1
assert arena.distance2(a, b) == 162
```

The Python code intentionally uses two exact **substitute** backends: `DenseOracle` materializes the Gram triangle, and `ScanOracle` scans frozen vectors. Neither implements AF-F14's simultaneous asymptotic bounds. Test parameters are much smaller than the theoretical `L >= D^18` regime; they exercise the compiler rather than the black-box theorem. The 299,880 exact scalar checks are correctness evidence, not performance benchmarks. A first overly large dense-backend stress test hit its execution limit; the released suite uses smaller dense-backend runs, larger scan-backend runs, and exhaustive branching tests. No Lean verification or production Durable7 port was undertaken. The shared arena retains all versions and assumes sequential operations. The primary theorem assumes a known capacity and amortized rather than worst-case updates.

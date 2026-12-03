# Counting shared substrings in two text windows

The manuscript is available as `window_substring_index.pdf` and `window_substring_index.tex`. It gives a static exact index on one text. The two windows, factor length, and desired rank may change on each query. Bounds and their parameter ranges are in Theorem 1, Table 1, and Corollary 6 of the paper.

## Run the reference

Python 3.10 or later is sufficient. From this directory run

```shell
python3 -B code/verify.py
```

The supplied transcript is `verification.txt`. The tests use direct substring comparisons as their independent oracle. They exercise the suffix-class representation, previous-occurrence filter, pooled histograms, sparse-row computations, rank queries, and witnesses.

From the `code` directory, an interactive example is

```python
from window_matches import WindowMatches

text = "banana"
index = WindowMatches(text)
left, right = (0, 4), (2, 6)    # "bana" and "nana"
assert index.count(left, right, 2) == 3
assert index.count(left, right, 2, distinct=True) == 2
assert index.select_word(left, right, 2, 1) == (1, 2)   # "an"
assert index.select_word(left, right, 2, 2) == (2, 2)   # "na"
assert index.extension_quantile(left, right, 1) == 3
assert index.longest_common(left, right) == (3, 1, 3)   # "ana"
```

Windows are zero-based and right-exclusive. Ranks start at one. For positive factor lengths, an empty or too-short window contributes zero. Selection and quantile queries return `None` for a missing rank. Ordered pairs may overlap, and a start is allowed to match itself. Quantiles include zero common extensions.

## Code layout

| File | Role |
| --- | --- |
| `code/timeline.py` | Suffix array, adjacent common-prefix lengths, component merges, and length intervals for labels and predecessors |
| `code/range_index.py` | Canonical boxes, pooled histograms, sparse row products, and rank filters |
| `code/window_matches.py` | Text-window interface, quantiles, lexicographic selection, and longest-match witnesses |
| `code/verify.py` | Exhaustive, targeted, and seeded differential checks |

The high-space tradeoffs in Table 1 use an online thin-matrix multiplication theorem. The default Python backend implements the rare/frequent label split and evaluates the frequent-label dot product directly. A second backend, enabled by `WindowMatches(text, backend="materialized")`, implements the elementary near-linear-space option in Section 6. It automatically sets the row cutoff to the ceiling of the square root of the pooled nonzero count. It precomputes the heavy-row products and uses binary search for light-row lookups. Both backends use Python dictionaries during construction. Differential tests establish correctness at the tested sizes. The theoretical thin-product speedup is derived in the paper.

To compile the self-contained manuscript in a standard TeX Live installation, run `pdflatex window_substring_index.tex` twice. The references and links are embedded in the source.

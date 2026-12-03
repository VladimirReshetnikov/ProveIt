# Source inspection and dependence

Inspected through the GitHub connector on 3 December 2026. The user requested
that the claimed catalogued results be treated as correct. Their proofs were not
independently certified or rebuilt.

## Repository materials

| Path (under the named repository) | Use / inspection |
|---|---|
| ProveIt `docs/theorems/README.md` | Local CS package catalog, including fast matrix algorithms; blob `6e1afa1421fe849fd38574fa8abcfa3d1cf7848d` |
| ProveIt `docs/theorems/web/README.md` | Web source inventory and methodology; directory was listed separately, including the Anthropic and OpenAI CS subtrees |
| ProveIt `docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md` | AF-F03, AF-F12, AF-F14, AF-F16; precise model and dimension restrictions |
| ProveIt `docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/107.1-an-upper-bound-of-9-4-for-the-matrix.md` | Matrix exponent 9/4; blob `a724fc011f4ff461bb242f47c2955148c99787ce` |
| ProveIt `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md` and `379.6-the-matrix-multiplication-exponent-is.md` | Related later catalog family; not needed for the numerical reduction |
| ProveIt `docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research/README.md`, `paper.tex` | Prior full-history compiler, static masked product lemma, exact rank to modular word-RAM transfer, and conditional exponent 18/13; paper blob `1692636e81854ec0bdc317f1c8acbf4ff18827d6` |
| ProveIt `docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/tree_path_complexity/README.md` | Adjacent batched path workload and canonical interning idea |
| ProveIt `docs/design/README.md` | Existing designs and overlap audit; blob `3e373f34d0a6dd33faf867cbe6995d57e5fd90b3` |
| Durable7 `README.md` | Persistent collection semantics and exact net-change data structures; blob `a8e25464f331843ffff78c4a2b03df86ef592d43` |
| Durable7 `docs/reference/data-structure-catalog.md` | Targeted inspection of map, patch, sequence and checkpoint families; blob `722fa3500e69f793480a4fc5226ca3a2f52b6a11` |

Repository links: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems ; https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web ; https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design ; https://github.com/VladimirReshetnikov/Durable7 .

## Upstream hypotheses

- OpenAI, *An Upper Bound of 9/4 for the Matrix Multiplication Exponent* (2 Oct.
  2026), source pinned by the catalog at commit
  `3344da59991ed94f9ba711217b29c1d760badfa6`:
  https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Matrix-Multiplication-Nine-Fourths-October-2-2026 .
  The exact-rank interpretation and algebraic coefficient transfer also appear
  in the inspected ProveIt persistent triangle package. We reproduce the
  fixed-kernel modular lemma; we do not silently equate arithmetic and bit cost.
- J. Alman and V. Vassilevska Williams, *Truly Subquadratic 3SUM and Truly
  Subcubic APSP via Triangles in Sparse Lopsided Graphs*, Corollary 26,
  https://arxiv.org/abs/2610.06783v1 . As quoted in AF-F14: deterministic
  integer thin-product entry queries, B >= D^18, preprocessing/space
  O(B^2/D^0.063), query O(D^0.437), polynomially bounded entries.

## External prior-art screen

Web searches for two-range equality-pair counts, range inversions, range joins
across historical snapshots, dynamic set intersection, and static per-edge
triangle counting identified in particular:

- L. Duraj, K. Kleiner, A. Polak, V. Vassilevska Williams, *Equivalences between
  triangle and range query problems*, SODA 2020, pp. 30-47,
  https://doi.org/10.1137/1.9781611975994.3 ; https://arxiv.org/abs/1908.11819 .
  Static two-range equality/inversion and per-edge triangle equivalence, and
  the bound m^(2 omega/(omega+1)), are established prior art. Its order-to-
  equality first-differing-bit reduction is explicitly acknowledged.
- T. Kopelowitz, S. Pettie, E. Porat, *Dynamic Set Intersection* (2015),
  https://web.eecs.umich.edu/~pettie/papers/DynamicSetIntersection.pdf .
  This treats dynamic set witness/reporting operations, distinct from the
  weighted all-pairs range aggregate across arbitrary retained snapshots here.

## Novelty and restrictions

The proposed contribution is the selected-version canonical-diff compiler,
its two-dimensional dyadic expansion and net-variation parameter, and its
combination with frozen prefix-pair indexes and two-sided corrections. The
static masked-product exponent and first-differing-bit technique are not new.
The existing full-history compiler is not claimed as new either. The online
comparison is against the explicit full prefix-pair table at matched query or
space scale, not every possible online data structure. The literature search
was targeted, not exhaustive. No claim of world-first priority is made.

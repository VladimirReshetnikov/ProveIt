# Claim status

## Proved in the paper

- Exact port expansion and elimination preserve directed distances.
- Complete two-boundary linkage composition is associative.
- Retaining dirty bags, the root, query bags, and their LCAs leaves `O(k+1)`
  live bags, with constant structural change per mark insertion/removal.
- Shared centroid product tables remove the baseline-size logarithm from
  clean ancestor-corridor requests using `O(N log N)` tables.
- The published deterministic worst-case top-tree interface gives the general
  mutable `O(b³ log(k+2))` bound with the specified closure callbacks.
- Explicit live-record persistence gives `O(b³ log(k+2)+log²(k+2))` time and
  `O(b² log(k+2)+log²(k+2))` new cells under arbitrary branching.
- A direct path-decomposition specialization gives fully persistent
  `O(b³ log(k+2))` time and `O(b² log(k+2))` allocation.

The proof uses classical results only. It assumes no new rectangular
matrix-multiplication law, conjectural graph theorem, or unverified exponent.

## Implemented with its claimed asymptotic operation bound

`code/path_index.py`: immutable gap AVL, baseline disjoint sparse table,
current deviation accounting, exact arbitrary-terminal distance queries,
and complete restoration/branching behavior.

## Validated, with a deliberately slower implementation

`code/general_tree.py`: correct sparse general-tree reduction with full
boundary closure. Its all-ancestor corridor cache is quadratic in `N`, LCA
is by binary lifting, and queries explicitly traverse the live skeleton.
It is not the theorem's worst-case dynamic top-tree implementation.

## Supported by finite tests, not established by them

The included deterministic and randomized checks support the correctness of
the programs and the separator reduction. They do not substitute for proofs,
certify machine timings, or prove all possible input cases.

## Proposed contribution; priority not established

The particular combination of polynomial-width separator distance closures,
current-deviation dependence, arbitrary online terminals, and branching
persistence was not identified in the reviewed sources. This is not proof of
worldwide novelty. General persistence for bounded-treewidth optimization,
separator closures, virtual trees, and gap-product indexes already exist and
are credited explicitly.

## Not claimed

- A speedup for arbitrary graphs without a small fixed decomposition.
- Domination of every known dynamic or sensitivity-oracle tradeoff.
- Faster general-tree persistent operations for all `k=o(N)`; the square-log
  navigation penalty has the explicit improvement regime given in the paper.
- Unrestricted insertion of arcs outside the declared support.
- Negative-weight handling, free baseline replacement, or arbitrary scenario merging.
- Sublinear explicit path output, a production benchmark, or a formal proof assistant certificate.

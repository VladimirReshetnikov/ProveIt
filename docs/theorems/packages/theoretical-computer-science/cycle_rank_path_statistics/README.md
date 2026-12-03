# The cycle-rank law for batched path matrix statistics

Research note, 2 December 2026. Begin with `paper.pdf`.

## Results

This extends the ProveIt `tree_path_complexity` theorem to arbitrary graphs and strengthens its tensor comparison even on trees.

- **Unconditional:** the maximum subset-cardinality/rank ratio (fractional matroid density) of any indexed nonzero vector configuration is multiplicative under tensor products. It bounds the ratio of asymptotic ranks of independent matrix-product blocks and their linearly mixed workload, without rounding to an integer partition number.
- **Unconditional:** any family of distinct nonzero simple-path edge signatures of rank r>=2 on a graph with cycle rank g contains at most min(2^r-1, 3r+3g-3) signatures. Thus the loss is O(1+g/log(g+2)). A rank-one family has just one signature. The cycle rank of the selected basis paths' union suffices.
- **Sharp order:** planar subcubic series-parallel chains with g diamonds and 1+ceil(log2(g+1)) common-terminal paths give 2g+1 distinct signatures. Under the accepted flat rectangular multiplication formula the asymptotic-rank ratio is exactly (2g+1)/(1+ceil(log2(g+1))). Consequently the worst possible ratio is Theta(1+g/log(g+2)); the exact leading constant is open here.
- **Exact obstruction:** under the rectangular formula, for any fixed mixing configuration, the maximum ratio over retained subfamilies and feature dimensions is its fractional density. On trees of fixed signature rank r>=2 the exact worst-case ratio is 3-3/r, rather than the rounded constant 3. For very wide features the diamond examples require arithmetic exponent 4 in g, while explicitly producing all signature-block matrices requires exponent at least 5.
- **Algorithm:** under the accepted rectangular and direct-sum formulas, the predecessor's instance and worst-case arithmetic exponents persist for subpolynomial cycle rank. Route input is endpoints plus ordered oriented nonforest edges; structural preprocessing is deterministic and near-linear in that compressed input size up to polylogarithmic factors.

## Contents and reproduction

- `paper.tex`, `paper.pdf`: mathematical statements and proofs, model assumptions, sources, limitations, further research questions.
- `verify.py`: standard-library exact finite tests of density multiplicativity, hereditary graph inequalities, construction, signature reconstruction and aggregation.
- `verification.txt`: recorded output from running the test suite (17,829 exact assertions).
- `SOURCES.md`: GitHub source paths, retrieved blob IDs, dependency and novelty audit.
- `Makefile`: build and test.
- `SHA256SUMS`: integrity manifest, excluding itself.

Run `sha256sum -c SHA256SUMS` before modifying files. Run `python3 verify.py` for finite checks (Python 3.8+), and `make pdf` to compile the TeX with a standard TeX Live installation (AMS packages, Latin Modern, geometry, hyperref, microtype, xcolor, enumitem, booktabs). No network access is necessary to reproduce the tests or PDF.

The test program uses naive arithmetic, not the catalogued fast matrix multiplication algorithms. It is a finite regression suite, not a machine proof of the new statements or a validation of the imported claims. Formal arithmetic complexity is not bit complexity, approximate computation or wall-clock benchmarking. The new proofs are human-readable and not independently peer-reviewed or Lean-formalized. The source screen was selective rather than a complete survey of the thousands of catalogued results and external literature. No repository files were modified.

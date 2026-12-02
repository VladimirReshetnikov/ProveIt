# Dynamic pseudoinverses through rank changes

Research derivation dated December 2, 2026, based on the accepted claims in the
ProveIt theorem collection, including its `web` subdirectory.

## Main deliverable

Read **paper.pdf**. Its complete LaTeX source is **paper.tex**. The paper contains
the theorem statements, proofs, exponent optimization, related-work boundary,
and computational-model qualifications.

The principal results are:

1. **Rank-changing PSD matrices.** Under constant-support rank-one updates that
   preserve positive semidefiniteness, maintain Moore–Penrose inverse entries,
   kernel-projector entries, rank, pseudodeterminant, and the trace of the
   pseudoinverse. Nullity up to `O(n^0.503236)` permits deterministic worst-case
   update and entry-query cost `O_epsilon(n^(1.309914+epsilon))`.
2. **The entire nullity tradeoff.** For nullity `O(n^h)`, the paper proves the
   explicit piecewise curve `R(h)`, which is constant up to approximately
   `h=0.50323551464`, then curved, and then equals `2h` from approximately
   `h=0.68301270189`. It proves optimality of this curve only within the displayed
   cache implementation and inverse-backend parameter ledger.
3. **Arbitrary disconnected graph Laplacians.** The same balanced inverse
   exponent supports exact entry queries across arbitrary component merges,
   splits, and isolated vertices, without a nullity restriction. Effective
   resistance, component spanning-tree products, pseudodeterminant, and the
   trace of the pseudoinverse follow.

Preprocessing is `O_epsilon(n^(9/4+epsilon))`. The model counts exact field
operations and exact tests. This is not a bit-complexity or numerical-stability
claim. Full dense output is not provided at the single-entry query cost.

## Contribution boundary

The ordinary dynamic-inverse exponent near `1.30992` was already stated in
arXiv:2610.10494. Fixed-submatrix caching, rational-formula block inverses, and
low-rank pseudoinverse identities have established predecessors. They are
credited in the paper. The proposed new contribution is their precise synthesis
with changing coordinate anchors, endpoint moment caches, a growing-nullity
complexity law, and unrestricted disconnected Laplacians.

The mathematical reductions are proved in the paper under the accepted source
upper bounds. Worldwide novelty has not been certified. No new Lean
formalization or independent rebuild of the imported Lean development is
claimed.

## Reproduce the exact checks

Python 3.10 or later is sufficient; the verification scripts require only its
standard library:

```sh
make verify
```

Equivalently:

```sh
python3 code/verify_exponents.py
python3 code/verify_psd.py
python3 code/verify_graph.py
```

The scripts write JSON reports under `verification/`. The matrix code uses
dense rational arithmetic as an independently checkable reference. It is
**not an implementation of the fast asymptotic dynamic-inverse backend** and
does not provide empirical evidence for the asymptotic exponent.

The exact reference checks cover:

- all four Moore–Penrose identities and the kernel-projector identities;
- independent characteristic-polynomial pseudodeterminants;
- rank increases, decreases, and rank-preserving updates;
- anchors outside the update support and temporary redundant anchors;
- every ordinary-entry intermediate matrix's nonsingularity;
- rank-two Woodbury updates and anchor bordering/deletion;
- graph joins, splits, singleton components, weights, and connectivity forests;
- maintained determinant and trace scalars;
- exact polynomial elimination and Sturm root isolation for the exponents.

## Rebuild the paper and figure

```sh
make paper
```

The builder uses Tectonic when available, or a complete TeX installation with
`latexmk`. The already included figure PDF is sufficient to rebuild the paper.
To regenerate the plot, install Matplotlib and run:

```sh
make figure
```

The figure shows a proved exponent formula, not benchmark measurements.

## File inventory

- `paper.tex`, `paper.pdf`: complete manuscript.
- `code/`: reproducible exact checks, plotting, and compilation helper.
- `verification/`: actual results of the executed checks and the proof audit.
- `figures/`: vector PDF and PNG of the nullity tradeoff.
- `sources/source_manifest.json`: source commits, URLs, and dependency scope.
- `sources/accepted_input.txt`: concise mathematical statement of the imported
  upper-bound input, with provenance.
- `CHECKSUMS.sha256`: SHA-256 hashes for the final archive contents.

The archive intentionally contains no copy of the large upstream repositories
and no vendored primary research articles. Its manifest supplies the pinned
source locations.

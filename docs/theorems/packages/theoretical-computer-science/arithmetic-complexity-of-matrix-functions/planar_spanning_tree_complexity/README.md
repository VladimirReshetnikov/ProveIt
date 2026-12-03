# Graph-minor barriers for exact weighted spanning trees

Research packet, December 3, 2026. Start with `paper.pdf` (10 pages).

## Main results

For a connected graph G with a k-by-k square-grid minor, k >= 9, set r = floor((k-3)/6), m = floor(4r/3). Any real rational arithmetic circuit computing its weighted ordinary spanning-tree polynomial on a nonempty positive open set has nonlinear cost s satisfying

    border_rank_C(MM_m) <= 6s.

For the complete vector of edge-inclusion probabilities or endpoint effective resistances, the bound improves to

    border_rank_C(MM_m) <= 2s.

In the vector case, the selected edge representatives of one disk in the prescribed minor model already suffice. All affine operations and arbitrary real constants are free for the lower bounds. Under ProveIt web entry 379.6, the lower bounds are Omega(k^(9/4)), hence Omega(treewidth^(9/4)) for planar graphs and, with class-dependent constants, every fixed proper minor-closed class. Standard planar nested dissection supplies the matching exponent 9/8 on square grids, on bounded-degree planar graphs of treewidth Theta(sqrt(N)), and on an explicit planar bipartite subcubic family. This holds on any open box of positive conductances, however small.

## Contents

- `paper.tex`, `paper.pdf`: complete statements, proof, model, bibliography, limitations, and research questions.
- `verify.py`, `verification.txt`: actual dependency-free finite modular verification and explicit grid embedding tests.
- `SOURCES.md`: retrieved catalog paths, blob hashes, assumptions, and novelty comparison.
- `PROOF_AUDIT.md`: proof-critical points and limitations.
- `Makefile`, `SHA256SUMS`: build and integrity instructions.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

The Python tests use exact integer arithmetic modulo 1,000,003. They do not verify the upstream theorem or asymptotic lower bounds. The PDF uses pdfLaTeX and standard AMS, Latin Modern, microtype, geometry, fancyhdr and hyperref packages. Rebuilding may change PDF metadata.

The numerical exponent is conditional on the source result accepted as requested. The finite transfer inequality uses the classical response differential, independently of the numeric exponent. The work adapts the catalog's planar shifted-Laplacian construction but treats unshifted ordinary trees, minor degeneration, and grid/treewidth consequences. A targeted novelty screen is not exhaustive. No Lean formalization or repository changes were made.

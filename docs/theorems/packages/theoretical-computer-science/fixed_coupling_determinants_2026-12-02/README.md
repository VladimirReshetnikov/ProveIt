# Fixed-coupling hardness of expected determinants

Research extension prepared on December 2, 2026.

## Main contribution

The ProveIt rank-two annealed determinant paper encodes a matching polynomial by averaging determinants of diagonal random matrices, and obtains one-query exact hardness using exponentially fine numerical perturbations. This note removes those perturbations by replacing each edge with an odd path and attaching dangling paths to equalize the boundary degrees. All nonzero update directions now have two unit entries, and all random update multipliers belong to the fixed set `{1/q, 3/q}`, for any fixed integer `q >= 12`.

For a subcubic base graph H with v vertices and e edges, choose an odd length L at least 3. Write P_j for the partition function of the j-vertex path at t=1/q^2. The resulting expanded graph G has N=v+(3v-e)(L-1) vertices. The exact identity is

    E det M_G = C Z_H(1/B),
    A = P_(L-1), R = A + 3t P_(L-2),
    C = A^(2v-e) R^v,
    B = q^2 (q^(L-1) R)^2.

B is an integer. For L >= v the matching coefficients fit in base B, so one exact evaluation recovers the entire matching profile of H. This implies single-query metric hardness from the binary permanent and #P-hardness in the usual polynomial-time Turing sense. Choosing L as the smallest odd integer at least max(3,v^k) produces arbitrarily high polynomial girth. On the same promise family the known prefactor C alone gives relative error exponentially small in L. O(N) accuracy bits suffice for exact digit recovery. The weighted variant inherits superpolynomial degree-component border complexity from the accepted sparse-permanent theorem. A separate exact time upper bound uses the accepted AF-E01 clause-sensitive counting theorem.

## Files

- `paper.tex`, `paper.pdf`: complete mathematical note, definitions, proofs, example, model distinctions, and bibliography.
- `verify.py`: exact, dependency-free finite tests of the algebra and reductions.
- `verification.json`: output of the executed tests. The seed is fixed.
- `sources.md`: source paths, hashes, dependency and novelty scope.
- `PROOF_AUDIT.md`: claims, key hypotheses, limitations, and audit checkpoints.
- `Makefile`: rebuild and verify.
- `SHA256SUMS`: integrity checksums for the delivered files (excluding itself).

## Reproduce

Use Python 3.10+ and a LaTeX installation with the standard AMS packages, lmodern, microtype, needspace, geometry, booktabs, xcolor, and hyperref.

```sh
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS  # run against the original delivered files before rebuilding
```

The tests use exact rational/integer arithmetic and include independent sign enumeration, independent matching recursions, all labeled four-vertex graphs, selected larger graphs, and degree-splitting tests on binary permanent instances. The tests are finite evidence, not a formal proof. The mathematical proofs are in the paper; there is no claimed Lean formalization. The imported recent web results are treated as assumptions, as requested, and are not independently replayed. Global historical priority is not established.

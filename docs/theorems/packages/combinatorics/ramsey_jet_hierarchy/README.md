# The Higher-Order Obstruction Hierarchy for Euclidean Ramsey Sets

Research note — 2 December 2026.

## Results

- Intrinsic diagonal jet tests are invariant under finite separable extensions of the coordinate field.
- For a full-affine-span rational-function configuration over a real number field, jet order `rD` suffices, where `r` is the generic tensor-evaluation rank and `D` is the maximum right-coordinate row-cleared degree. The algorithm is polynomial in the expanded degree model using exact field operations.
- For unions of dihedral/permutation orbits in dimension `2b`, Ramsey-ness is equivalent to equality of positive measures on squared angular frequencies. The first differing moment of index `k` forces exact first jet failure at order `2k`.
- Explicit pairs of positive atomic measures yield the sharp first failure order `4b-2` within that family, with all lower tests passing. The intrinsic coordinate field has transcendence degree one.

The only nonclassical imported input is OpenAI Math family 172, assumed correct as requested. The new proofs are mathematical, not newly Lean-checked. Novelty is provisional, not a priority or peer-review claim. No repository files were changed. The selected problem is Euclidean Ramsey theory and its effective recognition; no universal bound in fixed dimension outside the specified orbit class is claimed.

## Contents and reproduction

- `paper.tex`, `paper.pdf`: full proof and compiled nine-page manuscript.
- `verify.py`, `verification.txt`: exact moment and formal series tests and 52 local-kernel/truncated-linear-system rank comparisons. The rational series base is not itself a non-Ramsey example.
- `SOURCES.md`: source provenance and scope of related-work check.
- `Makefile`, `requirements.txt`, `SHA256SUMS`: build and integrity information.

Use Python 3.10+ and SymPy, and a standard TeX Live installation with Latin Modern, amsmath, amssymb, amsthm, geometry, mathtools, booktabs, microtype and hyperref.

```sh
sha256sum -c SHA256SUMS
python -m pip install -r requirements.txt
make verify
make paper.pdf
```

The finite checks supplement the general proof; they do not prove the imported theorem or formally verify the new proofs.

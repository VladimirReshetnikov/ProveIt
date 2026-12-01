# Undecidable Hasse principles and fractal rational-point closures on nearly round octics

Research note, 2026-12-01. Start with `paper.pdf` (11 pages). The complete source is `paper.tex`.

## Results

The unconditional geometric transformation takes any rational quadratic system and produces a degree-eight integer polynomial defining a smooth geometrically integral affine hypersurface, with entire real locus a strictly convex analytic sphere arbitrarily close to round and integral points over every p-adic completion. Its rational points are empty exactly when the source system is insoluble, and otherwise infinite. This combines the two neighboring ProveIt spherical constructions, improving the degree-twelve Hasse construction to degree eight and adding the local-global and complex smoothness promises to the earlier nearly round octic construction.

A marked variant preserves exactly the projection of rational points to bounded coordinates, and hence the projection of their compact closure. Under the extra integer-definability theorem cited by the degree-twelve package, a single octic can have a rational-point closure with continuum-many connected components and a coordinate supremum of Turing degree 0'. A projective-resolution corollary retains the real and rational loci; the projective embedding degree is not bounded. The fixed-dimension and many-one-completeness strengthening also uses the extra integer-definability input.

## Contents

- `paper.tex`, `paper.pdf`: complete mathematical proofs and comparisons.
- `code/compiler.py`: exact compiler from quadratic lists with optional marks, explicit C2 scale, and terminating complex-smoothness search over the rationals. The general search can be expensive.
- `code/verify.py`, `code/verification.json`: exact tests and recorded results.
- `code/constant_no.json`, `code/linear_yes.json`: source examples and their fully smoothness-checked compiled JSON outputs.
- `code/marker_yes.json`, `code/marker_yes_candidate.json`: marked source example and intermediate candidate with correct geometric scale and an exact rational lift. The exact complex-smoothness check was not completed for this example in the session; the JSON expressly does not certify it. The proof of general terminating search is in the paper.
- `source_manifest.json`: exact inspected repository paths, blob identifiers, and external premise.
- `SHA256SUMS`: checksums of delivered files.

## Reproduce

Python 3.10+ and SymPy 1.14.0 were used for the exact checks. Run:

```
python -m pip install -r requirements.txt
python code/verify.py
python code/compiler.py code/constant_no.json --output /tmp/no.json
python code/compiler.py code/linear_yes.json --output /tmp/yes.json
```

For the marked example, use the compiler without `--skip-complex-check` to run the complete search; this may take substantially longer. The skip switch is only for generating intermediate geometric candidates and must not be confused with a certified smooth output. Input is JSON with `nvars`, and `quadratics`, a list of sparse polynomials represented by lists of `[integer coefficient, exponent vector]`. Optional `marker_count` marks the first specified number of source coordinates; the caller is responsible for the norm-at-most-1/4 promise on their rational projection. The compiler is not a rational-solvability decider or a promise recognizer. Use an arithmetic circuit to reduce arbitrary input polynomials to quadratic equations first, as described in the paper. The code uses `r` for the auxiliary coordinate called `z` in the paper.

Rebuild the PDF using a standard TeX Live installation:

```
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The supplied PDF was compiled successfully; the LaTeX log has no overfull-box or unresolved-reference warnings. Finite checks support the algebraic construction; the proofs establish the general statements. Neither the upstream proofs nor a new Lean formalization were run. No explicit universal integer-definition or halting polynomial, numerical universal dimension, or optimized running-time bound is claimed. The main result assumes family 004 only for undecidability; the topology and fixed-dimensional completeness applications separately assume the integer-definition theorem of Bhargava–Burungale (arXiv:2611.16130v2), also cited in the existing degree-twelve package. Novelty is a candidate relative to the inspected work, not independently established historical priority. No repository files were changed.

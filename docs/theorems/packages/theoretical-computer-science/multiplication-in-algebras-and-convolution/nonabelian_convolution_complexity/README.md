# The Exact Complexity of Nonabelian Convolution

Research note, December 2, 2026. Conditional on the exact rectangular matrix multiplication formula in OpenAI family 379 (as catalogued in ProveIt).

## Contents

- `paper.pdf`: compiled 11-page research report, full statements and proofs.
- `paper.tex`: complete LaTeX source, with links to the imported result and literature.
- `verify.py`: standard-library Python verification and illustrative numerical exploration.
- `verification.txt`: output of a successful verification run.
- `phase_thresholds.csv`: approximate critical thresholds and maximizing types for selected extraspecial groups.
- `phase_curves.csv`: sampled exponent excess curves for four group parameters.
- `SOURCES.md`: source provenance, assumptions, and novelty boundary.
- `Makefile`: build and check commands.
- `SHA256SUMS`: SHA-256 hashes of the included deliverables (excluding the checksum file).

## Main results

1. An exact entropy variational law for multiplication over the tensor powers of split semisimple algebras, including rectangular matrix-valued convolution on direct powers of every fixed finite group. Matching lower bounds hold for circuits that mix all Fourier blocks and all independent instances.
2. The exact criterion for an output-linear exponent when the two outer channel dimensions grow at the same rate and the inner dimension is one.
3. A sharp change at parameter `m=6` for the group of order `2^(2m+1)`: for `m<=5`, onset is quadratic at the typical-block threshold; for `m>=6`, rare Fourier blocks delay the threshold and produce a kink. The actual threshold tends to 1/2 as m grows, while the typical-block prediction tends to 1/4.
4. The same exact exponent for the scalar trilinear test contraction, and for the scalar with its gradient or a Hessian-vector product.

## Reproduce

Python 3.10+ (standard library only) and a LaTeX installation with the packages loaded in `paper.tex` are sufficient.

```sh
python3 verify.py
make pdf
sha256sum -c SHA256SUMS  # before rebuilding/re-running, if verifying the original archive
```

The Python checks use exact integer arithmetic for the small group representation/convolution identities. The numerical threshold computations are diagnostic approximations, not certified global optimization. They do not implement the assumed fast matrix multiplication circuits. The paper's qualitative phase theorem and exact optimization formula have analytic proofs independent of the diagnostics.

## Scope

These are nonuniform unrestricted formal arithmetic circuit exponents with arbitrary fixed positive slack, not bit-complexity, bounded-coefficient, uniform circuit-generation, or floating-point stability claims. The exact rectangular exponent is accepted as requested; the upstream proof was not rebuilt, and the new report has not been formalized in Lean. The literature and repository overlap searches were targeted, not exhaustive. Scalar group algebra character-degree moments are classical; novelty is proposed for the anisotropic entropy law and particularly the sharp typical-to-rare transition.

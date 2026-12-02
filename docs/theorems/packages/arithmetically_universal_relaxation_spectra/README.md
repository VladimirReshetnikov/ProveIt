# Arithmetically universal relaxation spectra

Research note, 1 December 2026.

## Main conclusions

Taking the single-fold Diophantine representation theorem in OpenAI/math family 242 as correct, the paper proves a fixed-dimensional, bounded-degree family of reversible Markov chains on a decorated orthant lattice. The stationary probability law is the same explicit product-geometric law for every parameter. Its conjugated bounded stoquastic Hamiltonians have rational entries and one common known simple ground state. The transition rates have a fixed rational numerator/denominator degree bound of five.

For the standard c.e. set W_e:

- The interval (0.03, 0.05) is free of spectrum, and the spectral projector on (0, 0.04) has rank exactly 2|W_e|.
- Positive gap is equivalent to finiteness of W_e and is Sigma^0_2-complete. Low positive spectrum is discrete with possible accumulation only at zero below the fixed cutoff.
- The exact count holds on each reflecting finite box. There is no uniform computable stabilization radius, even on a subfamily with a known positive gap lower bound and at most two low excited states.
- Even under that positive-gap promise, the gap cannot be uniformly approximated to absolute error 0.01. The band projection is nevertheless uniformly computable in its action on computable vectors.
- All bounded stationary observables satisfy a uniform stretched-exponential covariance estimate. The exponent 1/2 is optimal within the wider explicit residual construction class.
- Separately, a dense reversible rational-rate model realizes every right-c.e. real in [0,1] as its exact gap. This second construction is not finite-range.

The low-energy count, including the ground state, is stable under arbitrary bounded self-adjoint perturbations of norm <0.01. The paper distinguishes this stability from stability of gaplessness, which is not asserted.

## Contents

| File | Purpose |
|---|---|
| `paper.tex`, `paper.pdf` | Standalone LaTeX source and compiled 12-page manuscript with complete downstream proofs |
| `code/verify.py` | Exact gate compiler, finite-box Hamiltonian generator, and rational inertia tests |
| `code/compile_poly.py` | Command-line compiler for an arbitrary supplied integer polynomial |
| `code/example_polynomial.json`, `code/example_compiled.json` | Decidable surrogate input and compiled quadratic gate system |
| `code/verification.json`, `code/verification.txt` | Actual executed regression results |
| `SOURCES.md`, `proof_audit.md` | Repository provenance, literature comparison, and proof limitations |
| `SHA256SUMS` | Integrity hashes for the delivered files |

## Reproduce

Python 3.9+ and a standard TeX Live installation suffice; no third-party Python package is required.

```sh
sha256sum -c SHA256SUMS
python3 code/verify.py --output /tmp/verification.json --compiler-output /tmp/example_compiled.json
python3 code/compile_poly.py code/example_polynomial.json /tmp/compiled.json
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

A polynomial input consists of `input_count` and `terms`, where each term is `[integer_coefficient, exponent_vector]`. Variables must be nonnegative integers; the first variables may be external parameters. The compiler outputs a list of `const`, `add`, and `mul` gates, one natural witness variable per gate, plus a final equality. Squaring and summing the residuals gives the quartic normal form Q. The universal polynomial itself is not supplied by the source in numerical form.

The executed tests include 80 canonical assignments, 960 single-wire perturbations, and 24 exact finite-box Hamiltonians for six explicit decidable residuals. Every box is tested by rational symmetric inertia at zero and three cutoffs inside the spectral-free interval; the tests also check detailed balance, the exact ground vector, antisymmetric eigenvectors, and a finite example of the balanced dense model. These calculations are finite regression checks, not formal proofs of the infinite-volume assertions.

## Scope and limitations

The manuscript uses the imported arithmetic theorem as requested, and proves the subsequent results analytically. The catalog's package and web indexes, the relevant web theorem and formalization scope, and nearby thermal packages were inspected through GitHub. This was a selective research survey, not an exhaustive audit of all catalog statements. The source theorem does not specify all numerical arithmetic constants; therefore the fixed dimension and universal polynomial coefficient list are existential. No numerical universal chain, new Lean verification, independent peer review, or proof of worldwide novelty is claimed. The local construction is a bounded operator on an infinite-dimensional occupation lattice, not a translation-invariant thermodynamic-limit spin Hamiltonian. Nothing was written to GitHub.

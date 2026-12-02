# Binary tensor-product transforms: sharp logarithmic exponent

Research packet prepared 1 December 2026 for ProveIt.

## Main result (relative to the assumed source theorems)

For a direct sum of tensor products of invertible 2-by-2 matrices over an arbitrary field, with exactly k >= 1 nonmonomial factors per block and total input dimension h, the optimal weighted binary linear-circuit size lies between c h sqrt(k) and C_alpha h k^alpha, for every alpha > 1/2. The constants are uniform across fields, dimensions, factors and number of blocks. The lower bound also applies to the geometric border of uniquely solvable binary feedback systems plus a small global rank correction. If all factors are monomial, the weighted linear-gate count is zero.

Consequences: the logarithmic exponent of Boolean-lattice zeta/Möbius transforms and union/intersection convolution is 1/2, including characteristic two. Disjoint subset convolution has an O_alpha(2^d d^(1+alpha)) division-free arithmetic circuit, improving the classical ranked-transform O(2^d d^2) bound for alpha in (1/2,1). A matching lower exponent for disjoint convolution is not claimed.

## Contents

- `paper.tex` — full proof, imported statements, scope, source links and research questions.
- `paper.pdf` — compiled, 12-page research note.
- `verify_identities.py` — reproducible exact symbolic algebra checks and 300 small finite-field convolution tests. Requires SymPy. The script is a check of finite identities, not a fast implementation of the imported algorithms or a machine proof of the asymptotic theorems.
- `verification.txt` — output of the executed verification script.
- `SOURCE_NOTES.md` — provenance, specific imported dependencies, search scope, and novelty limitations.
- `Makefile` and `requirements.txt` — build and test commands.

## Reproduce

Install Python 3.10+, SymPy, and a standard LaTeX distribution providing pdfLaTeX, amsmath, amsthm, lmodern, microtype, and hyperref. Then run `make verify` and `make pdf` (or the commands in the Makefile). No network access is needed to compile the proof or run the identity checks.

## Status

This packet takes the specified catalogued theorems as true, as requested. The characteristic-two two-phase degeneration, dual-list projection argument, four-use mixed-kernel reduction and convolution transfers are derivations in the note. The upper bounds use the catalog's grid and polynomial-multiplication theorems. The finite tests passed; the new proof has not been independently refereed or Lean-formalized, and publication priority is not established. The endpoint alpha=1/2 for the upper bounds and a sharp exponent for disjoint convolution remain open. The results concern exact arithmetic circuit size, not uniform bit complexity or floating-point speed.

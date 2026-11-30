# Dirichlet GRH in intuitionistic primitive recursive arithmetic

Read **report.pdf** for the eighth translation addendum. **report.tex** is the entry point for the complete LaTeX source. The comparison is against ProveIt commit `36001bdd36a7aa5049c0b7f52f94b26bd45cdd8c`, where the base report incorporates parts 1–6 and the separate addendum contains part 7.

The endpoint is the literal object judgment `Prf PRAAx [] RiemannIPRA.GRH`. This package derives monic division and the signed scale-comparison rules in that calculus. It provides mathematical proofs of the finite-height analytic strip, the Jacobi detector estimate, labelled finite rank extraction, and the projective flag height inequality. The uniform automorphic inputs for the actual lifts, and the closed endpoint, remain open.

## Reading the results

| Location | Result and verification |
| --- | --- |
| `cert/` | Canonical monic quotient and remainder, coefficient identities, and equivalence of the literal divisor mask to zero remainder. Object proofs in Lean and independent small-case exhaustive tests. |
| `analytic/` | Quadratic-character interval bound and theta shell moment. Explicit strip near real part one for every character. Fifteen rational complex-disk certificates, their verifier, a verified family of finite Cauchy object proofs and three numerical-prime Gram object identities. |
| `spectral/` | Lower-tail certificate, search over generator words, deterministic selection of original short columns and quantitative pivot bounds. Proof covers both explicit target matrices and implicit orbit correlations. Exact finite examples. |
| `flags/` | Flag grades for rectangular integral gauges and Hermitian norms, a lower bound in every finite algebraic extension, and a rank-interval recursion for the labelled short determinant. General argument on paper, three checked binary object rules and an exact rational implementation. |
| `comparison/` | Signed upper and lower determinant rows, their sharp rounding reserve, and the improved retained-cost comparison. Object derivations in Lean and rational regression checks. |
| `provenance/` | Source blob identifiers, individual acceptance conditions for all 21 obligations, and aggregate replay records. |

The [pinned translation report](https://github.com/VladimirReshetnikov/ProveIt/tree/36001bdd36a7aa5049c0b7f52f94b26bd45cdd8c/Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation) contains the earlier conclusions used here. The [seventh addendum](https://github.com/VladimirReshetnikov/ProveIt/tree/36001bdd36a7aa5049c0b7f52f94b26bd45cdd8c/Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/addendum/part-7) supplies the previous polynomial interfaces and the simultaneous lower-margin verifier.

## Replay

Use a Python 3 environment (tested with Python 3.12 and SymPy 1.14) with assertions enabled. From the extracted package root:

```sh
python3 -B verify.py
```

For the Lean modules, use a checkout of the pinned ProveIt revision with the root project's Lean 4.32.0 toolchain and the package revisions in its Lake manifest. The analytic subproject has a separate toolchain. Set the absolute checkout path below and run:

```sh
repo=/absolute/path/to/ProveIt
python3 provenance/check_sources.py "$repo"
python3 -B verify.py --only-lean --repo "$repo"
```

To select an explicit Lake executable add `--lake /absolute/path/to/lake` and make the corresponding Lean executable available in the environment. The monic-division replay uses the compatibility transformation from the upstream part-5 artifact and builds its supplemental imports from source in a fresh temporary directory. The other new Lean files import the ordinary root object libraries. Each uses `#print axioms` for the named results. The audited host dependencies are `propext`, `Classical.choice` and `Quot.sound` or a subset. There are 39 audited declarations in five new Lean modules, including 21 in the monic division file. The proof terms produced have the object axiom family `PRAAx`. The final judgment for GRH is absent.

Rebuild the PDF on a standard TeX Live system with pdfLaTeX, Latin Modern, AMS packages, mathtools, microtype, fancyhdr, geometry, booktabs and hyperref:

```sh
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
```

Run `sha256sum -c SHA256SUMS` immediately after extraction to verify the distributed bytes. Rebuilding the PDF can change its byte hash.

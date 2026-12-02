# Exact local inference near the uniform assignment model

Research prepared with ChatGPT, November 30, 2026.

## Main result

Accepting the permanent lower bounds in the supplied repositories, exact computation of one off-diagonal probability in a product-weight random permutation requires

`exp(Omega((log N)^2/(log log N)^2))`

arithmetic operations even when the input weight matrix is symmetric, strictly positive, doubly stochastic, has every diagonal entry fixed at `1/N`, and lies in an arbitrarily small positive neighborhood of the uniform matrix. The lower bound holds on any nonempty relatively open positive patch of this affine space, and extends to bounded-depth arithmetic computation trees with comparisons.

The order-`N-1` Taylor polynomial of that one probability already inherits the lower bound, including ordinary coefficientwise border complexity. The proof uses a balanced permanent construction, symmetric doubling, finite reconstruction from a logarithmic derivative, and a normalized formal square-root recurrence.

## Contents

- `paper.pdf` — complete human-readable argument, assumptions, related work, limitations, and formalization plan.
- `paper.tex` — complete LaTeX source, with bibliography included in the source.
- `verification/verify_reduction.py` — reproducible exact rational checks; Python standard library only.
- `verification/verification.json` — recorded output of the verification script.
- `verification/independent_check.py` — independent permutation-enumeration checks, including a nonuniform base and actual relabeling of the single marginal.
- `verification/independent_check.json` — recorded output of those checks.
- `source_manifest.json` — exact repository revisions and principal source paths.
- `SOURCE_NOTES.md` — what was imported, what was proved here, and the limits of the novelty search.
- `reproduce.sh` — rebuild instructions for a normal TeX installation and the verification scripts.

## Reproduction

From this directory, run:

```sh
python3 verification/verify_reduction.py --output verification/verification.json
python3 verification/independent_check.py --output verification/independent_check.json
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The mathematical checks need only Python 3. The PDF uses standard LaTeX packages. Its bibliography is embedded, so BibTeX is not required.

## Status and precise scope

The new reduction is proved in the paper. The strong permanent lower bound is an explicitly imported premise, accepted in accordance with the request. The quantitative exponent is taken from the OpenAI manuscript, while its README describes the accompanying Lean result as eventual superpolynomial exact hardness. The Anthropic theorem independently gives a weaker `exp(Omega((log N)^(4/3)))` instantiation of the same reduction.

This package is not a complete Lean formalization. The Python checks are finite algebraic verification, not a proof of the asymptotic circuit lower bound. The paper includes a concrete formalization plan.

The operation model permits arbitrary real scalar constants and exact `+`, `-`, `*`, `/`, and, for computation trees, comparisons. This is not a lower bound for ordinary bit algorithms or numerical approximation. On a sufficiently tiny input neighborhood, the constant `1/N` approximates the answer extremely well.

Targeted literature searches did not find the precise combination of restrictions and scalar observable. This does not establish novelty or priority. The result is presented as a research candidate with a complete reduction, not as an independently certified breakthrough.

The AxiomMath repository was examined, but its ERH theorem is not a dependency of the selected result. No external repository was modified.

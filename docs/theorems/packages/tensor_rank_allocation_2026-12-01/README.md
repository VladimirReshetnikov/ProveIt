# Sharp allocation laws for partial-transpose rank

Research prepared for Vladimir Reshetnikov with AI assistance. December 1, 2026.

Start with **paper.pdf**. The complete editable source is **paper.tex** and the
six files in **sections/**. All displayed results are proved in the manuscript
from the explicitly accepted Euclidean-price and integral shifted-crossing
inputs. The new results have not been formalized in Lean.

## Main results

### 1. Three allowed types: exact allocation curve

For local dimensions `ceil(N^u), ceil(N^u), ceil(N^v)`, forbid the ordinary
partial-transpose type. In

`I = A_1^(Gamma_1) + A_2^(Gamma_2) + A_3^(Gamma_3)`,

give the third preferred matrix rank exponent `a`, and each of the other two
exponent `b`. The exact attainable condition is

`a >= 2u+v  OR  max(a-v,0)^2 + b^2 >= 4u^2+v^2`.

In the equal-dimension case, the least other exponent is `sqrt(5)` until
`a=1`, then `sqrt(5-(a-1)^2)` for `1<a<3`, and zero at `a>=3`.
The paper proves the full curve, the endpoint conventions, matching integral
constructions, and an explicit finite-dimensional error bound.

### 2. Arbitrarily many wires: two classes of types

Split all `2^(m-1)` transversal cut types by whether the first two wire
orientations agree. With rates `(u,v,t_3,...,t_m)`, put

`Q = sum(t_i^2, i>=3)`, `S=u^2+v^2+Q`, `T=sqrt((u+v)^2+Q)`.

Giving each type in the first class exponent `a`, and each type in the second
class exponent `b`, is possible exactly when

`a >= T  OR  b >= T  OR  a^2+b^2 >= 2S`.

The number of wires is fixed while the size parameter grows. The complete
asymmetric region is the additional conclusion; the two-wire case, balanced
point, and one-class corners are credited to prior results.

### 3. Three unequal rates: an exact geometric Perron law

For positive rates `(a,b,c)`, let `rho` be the largest eigenvalue of

`[[0,a,b], [a,0,c], [b,c,0]]`.

Equivalently, `rho^3-(a^2+b^2+c^2)*rho-2abc=0` and
`rho>sqrt(a^2+b^2+c^2)`. This is the exact optimum of the Euclidean
signed-vector obstruction for three allowed singleton types. It gives a
tensor-rank lower bound, a unique planar Gram certificate, and quantitative
stability. It does **not** determine the full unequal-rate tensor exponent.

The exact certificate at rates `(2,9,12)` gives `rho=16`. The best upper
exponent within the specified two-stage construction is `1+sqrt(226)`.
The remaining gap is explicitly left unresolved. The manuscript analyzes
both curved and grouped alternatives in that construction; ignoring the
grouped alternative would give an incorrect account for very unequal rates.

All rank conclusions cover every field and the fixed-format algebraic
border model. They make no claim about fixed positive numerical error or
positive-semidefinite decompositions.

## Files

| Path | Contents |
| --- | --- |
| `paper.pdf` | Complete research paper with statements, proofs, figures, limitations, and references |
| `paper.tex`, `sections/*.tex` | Complete LaTeX source |
| `figures/*.pdf` | Vector figures used in the paper |
| `figures/*.png` | Convenient image previews |
| `code/reproduce.py` | Exact symbolic certificates, deterministic numerical checks, and figure generation |
| `certificates/exact_checks.json` | Exact checks, rational primal/dual certificate, and two construction plans |
| `certificates/numerical_diagnostics.json` | Floating-point diagnostic results, explicitly separate from proof |
| `certificates/examples.json` | Four numerical examples, including a very unequal case |
| `certificates/runtime_versions.json` | Versions used for reproduction |
| `source_audit.md` | Exact overlap comparison and scope of the novelty review |
| `source_manifest.json` | Pinned sources and local retrieval hashes |
| `MANIFEST.sha256` | Checksums for the delivered project files |

## Reproduction

With Python 3, NumPy, SymPy, and Matplotlib installed:

```sh
python3 code/reproduce.py
latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
```

Alternatively run `make`. `make checks` repeats the exact and numerical checks
without regenerating figures. A normal TeX Live installation with the packages
listed in the preamble is sufficient. The PDF delivered here is compiled from
these same sources.

The code verifies algebraic identities and exponent plans; it does not print
the exponentially large integral coefficient tensors supplied by the imported
crossing construction. Those constructions are described precisely through
rank-index fusion in the manuscript. The symbolic identities are exact. The
200 seeded random Gram checks are supplementary diagnostics, not proofs.

## Attribution and novelty scope

The highlighted OpenAI paper is pinned at
`3344da59991ed94f9ba711217b29c1d760badfa6`; ProveIt is pinned at
`af989bd6904915ab589471681d9b4582812b452a`. The source audit includes the
`web` subdirectory, relevant full package papers, and current primary
literature. Prior common-budget and two-cut results are credited explicitly.
No identical selected allocation curves or Perron optimization were found
in that targeted review. This supports novelty relative to the reviewed
sources, not a certification of worldwide historical priority or an external
assessment of breakthrough significance.

The source theorems are accepted under the user's instruction. The archive
does not claim to have independently reverified those large source proofs.

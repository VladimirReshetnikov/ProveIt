# Two shorter arithmetic constructions in the theta-lift proof of Dirichlet GRH

Open **report.pdf**. The first construction uses a cyclotomic divided difference and one element of the inverse different to produce an exact identity correction to a frame operator. The second constructs the Frobenius-null directions required in the jet count using whole-block scalings and one linear form per remaining edge incidence.

The source snapshot is VladimirReshetnikov/ProveIt at `62adcb6aa2235f0223b4dea50558c891835829f9`. The mathematical arguments cover the actual inputs and outputs. The three standalone Lean files check the algebraic cores. A full port, rebuild of the GRH development and measurement of net line savings remain open.

## Contents

| File | Purpose |
| --- | --- |
| report.tex, seed.tex, nullframes.tex | Master LaTeX source and the two mathematical sections. |
| TraceOne.lean | Recursive construction of an integral numerator with trace one and complementary divisibilities. |
| SeedKernel.lean | Polynomial identity at roots, diagonal derivative and exact Gram change under replacement of signed pairs. |
| NullFrameCore.lean | Four coverage rules, universal cost inequality and stability of zero pairings under integral row combinations given semilinearity. |
| check_seed.py | Seven exact polynomial and orbit-norm tests. Six also compute the full Gram correction at a splitting residue prime. |
| check_null_frames.py | Constructs row changes in finite ramified rings, checks pairings, self-loops and determinant bounds, and compares sequential and direct constructions. |
| proposal_census.tsv | The 21 active proposal subtrees at the pin and eight historical comparisons selected for relevance. |
| source_anchors.tsv, check_sources.py | Source-line anchors with blob identities, and a verifier for the anchors and the active census. |
| verification/checks.txt | Commands' mathematical results, Lean version and axiom reports. |
| verify.sh | Rebuild the three Lean modules and run both families of arithmetic checks. |

## Reproduce the results

Use Lean 4.35.0 and Python 3 with SymPy (tested with 1.14.0). The Lean modules import Std only.

```sh
bash verify.sh
```

To check the source lines and proposal inventory, pass a local ProveIt checkout containing the specified commit. The script uses Git objects at the pin independently of the checked-out branch.

```sh
bash verify.sh /path/to/ProveIt
```

To rebuild the PDF in a configured TeX Live environment, keep all three TeX sources together and run the following command twice.

```sh
pdflatex -interaction=nonstopmode -halt-on-error report.tex
```

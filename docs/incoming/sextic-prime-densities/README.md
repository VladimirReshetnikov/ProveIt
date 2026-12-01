# How often can two sextic fields look alike?

Open **paper.pdf** for the full proof. The finite density thresholds are unconditional. The effective estimate and the recovery procedure for the joint splitting distribution use the AxiomMath theorem on totally real Dedekind zeta functions, including the repository's stated external arithmetic inputs.

## Reproduce the proof and checks

Keep the three TeX files together. With a standard TeX Live installation, run the following commands from the unpacked directory.

```sh
latexmk -pdf paper.tex
python classify.py
gap -q sextic_gap.g
python check_examples.py
```

The Python group enumeration requires Python 3.10+ and NumPy. The example checker requires SymPy. Run both with assertions enabled. The GAP verifier uses GAP and its TransGrp library. The recorded GAP run used GAP 4.14.0 and TransGrp 3.6.5.

| File | Contents |
| --- | --- |
| paper.tex | Main text, finite exhaustion, exact thresholds, common-closure and family theorems |
| explicit-examples.tex | Four explicit sextic polynomials and proofs of sharpness |
| effective.tex | Uniform smoothed prime sum and exact recovery under totally real ERH |
| classify.py | Exhaustive subgroup and quotient enumeration from all permutations of six letters |
| enumeration.txt | Recorded subgroup counts, minima and equality cases from that enumeration |
| sextic-results.json | Generators, pairwise group minima, full positive joint spectrum, equality records |
| sextic_gap.g | Independent computation using transitive groups and actions on conjugacy classes |
| sextic_gap.out | GAP transcript with assertions for the joint frontier and common-closure case |
| check_examples.py | Exact polynomial, real-root, finite-field and finite-group checks |
| example-checks.txt | Recorded example-checker results |

The identifiers 1–16 in the JSON refer to the generator records in that file. The paper's table and the GAP transcript use the standard GAP transitive-group numbers. In the JSON the fields of each winner record are the two local class labels, marginal group orders, common quotient order, joint group order, counts of fixed-point and full-type mismatches, and lists of the two kernels' permutation indices. Permutation indices start at zero in lexicographic order. The full 359-pair spectrum is a finite-group result. The paper supplies arithmetic realization proofs for the asserted sharp thresholds and the low-discrepancy cases.

Exact integer enumeration and ordinary mathematical proofs establish the new claims. The AxiomMath Lean file provides the external analytic theorem used in the finite-scale section. The new classification has no Lean formalization in this archive.

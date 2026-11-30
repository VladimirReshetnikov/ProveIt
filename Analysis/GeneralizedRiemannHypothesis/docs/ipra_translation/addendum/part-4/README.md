# Translating Dirichlet GRH into iPRA

Open **report.pdf** for the mathematical results. **report.tex** is the master TeX source. The section headed “The remaining theorem and how it would finish the translation” lists each original obligation, the precise estimate still needed and the order in which its parameters must be fixed.

The source revision is ProveIt `b2958fc80bbc0d9fb4f6095fc160895e4e5d467a`. The packet is the repository's literal `RiemannIPRA.GRH`. A closed proof of `Prf PRAAx [] RiemannIPRA.GRH` remains open. The supplied analytic Lean development is the starting point. We inspected its selected definitions and proofs. The builds below cover the new work and its included dependencies.

## Contents

| Path | Contents and verification status |
| --- | --- |
| `formal.tex`, `root_count.tex`, `native/` | Kernel-checked constructors of derivations in the repository's iPRA calculus for division, digits, linear-factor convolution, bounded quotient words and the equivalence between the literal linear-factor test and a modular root equation, including the sum over all first-power candidates expressed with the original power and remainder programs. The upstream LogFloor and RawEndpoint modules supply the pinned conditional receiver for the final GRH judgment. The companion paper proof counts the first-layer residues by bounding roots of two explicit polynomials. See the native README, source pins, and individual axiom audits. |
| `disk.tex`, `disk/` | Full unary primitive recursive symbol for the rational disk verifier, scoped compiler, general correctness proof, generated program, executable comparison vectors and two conditional transfer rules. Correspondence to the original Python is argued on paper and tested on exact inputs. Coded analytic soundness and the universal witness premises are open. |
| `definite.tex`, `classes/` | Paper proofs for definite isometry, class/level enumeration, short frames, and the ramified source dimension. Finite computations illustrate the constructions. |
| `selmer.tex`, `selmer/` | Paper proof of a finite Frobenius test at a marked stage, a classical counting argument, and a crystalline precision bound. Lean checks the abstract polarization identity and its finite-generator argument. Python checks finite examples of the mirror and precision calculations. |
| `restricted.tex`, `gauge.tex`, `checks/` | A short-span determinant criterion using projective minors, local distortion in the actual untwisted gauge, and the source index allowance. The signed criterion on the particular lifted columns remains open. |
| `remaining.tex` | Exact remaining proof obligations and the completion test for the resulting object derivation. |
| `provenance/`, `upstream/`, `native/upstream/` | Immutable source links, Git blob identities, replay records, the imported code needed to run offline, and upstream license notices. |

## Replay

Python 3.10 or newer suffices for the exact finite checks. All Python programs use the standard library. Run from this directory without Python optimization.

```sh
python3 -B verify.py
```

With Lean **4.32.0** on PATH, the following command additionally rebuilds the Lean modules in fresh temporary directories, audits the declared theorems and evaluates the generated vectors. Allow several minutes. To choose a specific executable, set the environment variable `LEAN` to its full path.

```sh
python3 -B verify.py --lean
```

The runner verifies pinned inputs and the two compiler source excerpts, compares regenerated Lean source and vectors byte for byte, and exercises the original rational reference using exact arithmetic. The Lean proofs of derivability construct inhabitants of the explicit object proof type. The printed Lean axioms apply to these host metatheorems. The two abstract mirror lemmas use no Lean axioms. The finite sample results are regression checks.

To regenerate the PDF with a standard TeX Live installation, run this from the directory containing `report.tex`.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex
```

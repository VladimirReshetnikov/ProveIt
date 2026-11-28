# Two shorter arguments for the Dirichlet GRH formalization

Read **report.pdf** for the proofs, their inputs, exact source links, and the difference between a shorter argument and measured net source savings. The first proposal computes finite Weil columns and uses the unitary supplied by the seesaw. The second improves an archimedean comparison-operator estimate by differentiating a Weyl relation.

## Contents

| Path | Purpose and status |
|---|---|
| report.tex and sections/ | Complete LaTeX source of the report. |
| lean/VacuumCoordinates.lean | Checked equality case of finite Bessel, detection on a line or span, semilinear coordinates and two-column transport. |
| lean/WeilColumn.lean | Checked column recovery, supports, phases, and semilinear transport after an additive automorphism preserves the lattice. The model is specified through its algebraic properties. |
| lean/FockTailArithmetic.lean | Checked recurrence for the two-sided commutator estimate and paired-factor bound. |
| ports/neighbour_witness.patch | Candidate replacement of two actual seesaw proof bodies. Applies cleanly to the pinned checkout. It adds 20 lines and removes 10 while bypassing six general statements and proofs in the specialized argument. It has not been built against the full GRH project. |
| ports/GaloisUnitAdapter.lean | Candidate concrete port using the alternative fixed-line/linear-functional proof. The shorter rescaled-column law is in WeilColumn.lean. The concrete port has not been compiled. |
| checks/ | Reproduction scripts and results. The finite test uses roots of unity as exact exponents modulo a prime. The comparison uses explicit chirped partial Fourier matrices in finite Schrödinger models. |
| audit/ | Inventory at the initial pin, subsequent proposal changes, representative historical bundles and disjoint old source ranges. |

## Source revisions

The Lean source and the guide were inspected in [VladimirReshetnikov/ProveIt at 14a6a5c3bf](https://github.com/VladimirReshetnikov/ProveIt/tree/14a6a5c3bfcba64efa6957ab9b6b3abe73ecfc64/Analysis/GeneralizedRiemannHypothesis). The formalization credits Levent Alpöge with Claude. The guide interleaves the Dirichlet development and a zeta reconstruction. The new arguments address the Dirichlet development.

The [second proposal snapshot at 82d756a44d](https://github.com/VladimirReshetnikov/ProveIt/tree/82d756a44de7a44a0a1a14ce974856bad9a1a835/Analysis/GeneralizedRiemannHypothesis/docs/proposals) has two additional proposals and omits two from the initial pin. Both sets were compared. A [final snapshot at a80edf9dc2](https://github.com/VladimirReshetnikov/ProveIt/tree/a80edf9dc2cec40211f119dc9609a497db8b1608/Analysis/GeneralizedRiemannHypothesis/docs/proposals) contains thirteen proposals. The additional coherent Gaussian generating-kernel and flag-density/Haar-factorization reports were compared. The files targeted here are byte-identical at all three pins. The audit describes the mathematical comparisons. Its literal-hit columns are supplementary search diagnostics.

- Lean toolchain leanprover/lean4:v4.35.0
- Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
- Initial Lean package tree d2cffc91b436c878e83da7fed8cd0a11589f2d0c
- Guide tree 4ba6c085e02fe79440e4ee53d6ab803ec77ac778
- Proposal trees 66f6a46ade854efacead87e7b08e3fb22d54bf96, dee7614c88d8d2a61d2c7ec155a812b4d4982f15, and bc235391a7c64dd46f8d50ce687feafb73c4da42

## Reproduction

Generate the PDF from the directory containing this file with a standard TeX Live installation.

~~~sh
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
~~~

In a Lake workspace with the indicated Mathlib revision and its built dependencies, supply the absolute path to the extracted script. It compiles and kernel-checks each of the three generic modules in a temporary directory.

~~~sh
lake env bash /absolute/path/to/checks/check_lean.sh
~~~

The two Python scripts use only the standard library. Run from the extracted archive.

~~~sh
python3 checks/finite_weil.py
python3 checks/check_fock.py
~~~

With a checkout at the initial pin and the whole proposals directory present, these commands check the patch context and recreate the baseline inventory. Replace the absolute paths with the actual locations.

~~~sh
git -C /absolute/path/to/ProveIt apply --check /absolute/path/to/ports/neighbour_witness.patch
python3 audit/audit_vacuum_proposals.py /absolute/path/to/ProveIt /tmp/proposal_inventory.csv
~~~

The finite-model tests and the scalar Lean proofs cover distinct parts of the argument. No modified full GRH build or independently measured net line saving is asserted. Upstream license and notice accompanying the source-context patch and the port draft are in ports/.

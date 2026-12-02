# Exact tensor extraction on trees

Research package prepared for Vladimir Reshetnikov, December 1, 2026.

## Read first

`paper.pdf` is the complete manuscript; `paper.tex` and `sections/*.tex` are its editable LaTeX sources.

The main result exactly computes **subrank and partition rank of every finite tensor power** of any finite, fully tagged direct sum of wire networks on a common tree, over every field. For the sum of the `m` single-edge wires of dimension `q`, it gives

\[
Q(X^{\otimes n})=\sum_{k_1+\cdots+k_m=n}\binom{n}{k_1,\ldots,k_m}q^{\min_i k_i},
\qquad \widetilde Q(X)=m q^{1/m}.
\]

The manuscript proves the precise leading constant, its dependence on `n mod m`, and the exact catalytic threshold

\[
Q_{\mathrm{cat}}(X^{\otimes s})=\left\lceil(mq^{1/m})^s\right\rceil-1
\quad(m,q\ge2).
\]

This is an exact local-linear-map model with a nonzero, finite catalyst returned unchanged. The integer endpoint is excluded even when the asymptotic capacity is itself an integer. The paper also determines the coordinatewise minimal edge-price spectrum of every tree, realizes the path optimum through the Euclidean-price theorem, and gives two explicit tensor families with identical ordinary bipartition ranks at every power, while the ratio of their asymptotic subranks is unbounded as the parameter grows.

## Contents

- `paper.pdf`, `paper.tex`, `sections/`: full proofs and bibliography.
- `code/exact_checks.py`: exact arithmetic and sparse tensor witness checks; Python standard library only.
- `data/checks.json`: complete recorded results of the exact checks.
- `data/build_validation.json`: compilation, reference, and visual-review record.
- `code/make_figures.py`: regenerates publication figures using NumPy, SciPy, and Matplotlib.
- `figures/`: PDF figures and PNG previews.
- `data/figure_data.json`: numerical plot data.
- `notes/source_and_novelty_audit.md`, `notes/sources.json`: inspected sources, snapshot pins, and novelty limits.
- `notes/formalization_plan.md`: precise formalization tasks; no unverified Lean file is presented as a proof.
- `BUILD.md`: reproduction instructions.
- `MANIFEST.sha256`: checksums for the delivered files other than the manifest itself.

## Validation

The exact checker verifies 48 uniform path/star examples, 9 general mode/multiplicity examples, and 8 equal-flattening pairs over rational and finite fields. Sparse witnesses enumerate 87,268 input support terms. It also checks an entire small returned-catalyst tensor and a larger exact power certificate. These computations verify witnesses; the manuscript supplies the general optimality proofs.

## Source and novelty status

The source Euclidean-price theorem is accepted as requested. The finite tree theorem and the strict catalytic boundary use Naslund's classical diagonal partition-rank lemma; the geometric optimizer uses the OpenAI theorem. The arbitrary-tree minimal spectrum additionally uses Strassen's classical spectral duality. The telescoping catalyst construction is credited to Chen, Chitambar, Duan, Ji, and Winter (2010).

The targeted audit found no matching complete finite-power formula, periodic-prefactor theorem, and strict catalytic ceiling in the inspected material. This is a research result with complete deductions and a bounded novelty audit, not a claim of established historical priority or resolution of a famous open conjecture.

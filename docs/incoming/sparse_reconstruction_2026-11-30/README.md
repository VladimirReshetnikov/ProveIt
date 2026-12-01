# Sparse observations on noisy trees

**Sharp budgets, exact capacity selection, and an iterated-logarithm phase boundary**  
Research draft — November 30, 2026

This package contains a mathematical manuscript, its LaTeX sources, reproducible finite checks, and a record of the proof dependencies and review. The main subject is recovering a uniformly random four-state root symbol from selected descendants after transmission through noisy tree edges.

## Results

### 1. A sharp observation-budget law

Consider any finite rooted tree with symmetric ferromagnetic four-state channels. Choose observed terminals before seeing their states. Suppose every candidate terminal has the same total squared attenuation

\[
A=\prod_{e\text{ on its ancestral path}}\lambda_e^2.
\]

Write \(\mathcal I_{\mathrm{full}}\) for the normalized quadratic posterior information from all terminals, and \(\mathcal I_k^*\) for its maximum using at most \(k\) terminals. The manuscript proves

\[
10^{-6}\min\{\mathcal I_{\mathrm{full}},kA\}
\leq \mathcal I_k^*
\leq \min\{\mathcal I_{\mathrm{full}},kA\}.
\]

The constants do not depend on the depth, degrees, channel parameters, or number of terminals. The lower constant is explicit and deliberately unoptimized. The information normalization is zero for no information and one for exact recovery; a single terminal contributes exactly \(A\).

For an infinite tree with one fixed channel parameter \(0<\lambda<1\), whenever complete levels retain nonvanishing information, appropriately chosen sets of at most \(\lceil\lambda^{-2n}\rceil\) depth-\(n\) terminals also retain nonvanishing information. Conversely, any sequence with \(|S_n|\lambda^{2n}\to0\) loses all information.

### 2. One greedy ordering for every capacity budget

Repeatedly adding the terminal with the greatest increase in nonlinear capacity is **exactly capacity-optimal at every budget**, including arbitrary tie breaking. This holds without equal terminal attenuation. The same ordering gives a universal constant-factor approximation to optimal quadratic posterior information. Under equal attenuation it achieves the budget law above.

Exactness concerns capacity, not Bayesian information. A four-terminal rational example in the manuscript demonstrates the distinction: the unique capacity-optimal pair is not the information-optimal pair. The verification program includes exact rational posterior calculations and rational interval certificates for all six candidate capacities.

The algorithmic bounds count real-arithmetic, square-root, and comparison operations. The package does not claim an exact polynomial bit-complexity algorithm for comparing nested radicals.

### 3. An explicit critical random environment

The manuscript constructs a regular tree whose channel environment is random but shared by every edge in a given generation and known to the observer. Its reconstruction phase is exactly

\[
c>\frac32
\quad\text{or}\quad
c=\frac32\text{ and }b>1.
\]

All other parameter pairs give nonreconstruction almost surely, including \(c=3/2,b=1\). Every model in this family has zero exponential growth of its realized squared signal and exponentially growing expected squared signal. The distinction is resolved by finer iterated-logarithm terms. The paper specifies the channel construction and derives the corresponding optimal sparse observation cost.

## Dependencies, novelty, and proof status

The deterministic capacity sparsification and greedy-optimization theorems are proved in the manuscript without a probabilistic assumption. Their broadcasting consequences use the preserved posterior class and moment-saving inequality from Proposition 3.2 of the four-state threshold manuscript in family 229 of `openai/math`, accepted as an input for this research task.

The transfer from capacity to posterior information uses Myeongjin Kang's existing weighted-capacity theorem and its explicit constants. Christopher D. Long's earlier heterogeneous capacity extension is also credited. These capacity extensions are prior work and are not claimed as new here. The environmental argument uses the classical Erdős–Feller–Kolmogorov–Petrowsky integral test, and the greedy argument credits classical concave resource allocation.

The proposed research contribution is the observation-budget theorem, its capacity-based sensor ordering, and the explicit environmental application. A targeted search did not locate these combined statements. This bounded search does not establish priority or certify a breakthrough. No named prominent open conjecture is claimed resolved.

The package contains human-readable proofs and finite computational checks. It has **not** undergone human peer review and contains **no Lean formalization**. The finite checks do not reprove the imported posterior inequality, the weighted-capacity theorem, or the infinite environmental phase transition.

## Package contents

| File | Purpose |
|---|---|
| `paper.pdf` | Complete compiled research manuscript. |
| `paper.tex` | Main editable LaTeX source. |
| `sections/greedy.tex` | Exact capacity-greedy theorem and the capacity-versus-information counterexample. |
| `sections/environment.tex` | Random-environment construction, phase boundary, and sampling consequences. |
| `references.bib` | Bibliographic references, including source versions and prior work. |
| `build.py` | Build driver for the supplied sources. |
| `code/verify.py` | Standard-library Python program for the finite checks. |
| `verification.json` | Full recorded verification results and exact example values. |
| `sources.json` | Source provenance and dependency record. |
| `proof_audit.md` | Proof review, scope checks, and limitations. |
| `SHA256SUMS` | Checksums for the delivered package contents. |

No third-party manuscript or source-code copy is required to run the supplied finite verification program.

## Reproduce the finite checks

Run the following from the extracted package directory with Python 3:

```bash
python3 code/verify.py --output verification.json
```

The program uses only the Python standard library. Run it without Python optimization: its assertions are part of the checks, and it rejects execution with assertions disabled.

The recorded run uses seed `20261130`:

| Check | Completed cases |
|---|---:|
| Random binary trees for exhaustive capacity comparison | 160 |
| Greedy prefixes compared with exhaustive subset optima | 780 |
| Exact rational quantile-discrepancy and energy checks | 1,920 |
| Exact posterior subset evaluations in the five standard examples | 88 |
| Candidate pairs covered by the counterexample's rational capacity certificates | 6 |

The 88 standard-example evaluations include the empty subsets; counterexample evaluations are additional. Random-tree capacity comparisons use floating-point arithmetic and report zero discrepancy at the implemented precision. Quantile/energy checks, posterior calculations, and the counterexample's capacity interval certificates use exact rational arithmetic. These are distinct verification scopes.

## Rebuild the PDF

The build requires Python 3 and a TeX installation containing pdfLaTeX, BibTeX, and the packages declared in `paper.tex`.

```bash
python3 build.py
```

The conventional manual LaTeX build is:

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
bibtex paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

On a system providing `sha256sum`, the delivered file checksums can be checked before rebuilding:

```bash
sha256sum -c SHA256SUMS
```

The checksum file describes the delivered versions. Locally regenerated files may have different bytes even when their mathematical contents agree.

## Scope to retain when using the results

- The root has four equiprobable states, and the edge channels are symmetric and ferromagnetic.
- Terminal selections are nonadaptive to observed states and have unit cardinality cost.
- Equal cumulative attenuation is required for the simple budget formula; exact capacity selection has broader scope.
- Quadratic posterior information and Shannon mutual information are comparable here. Preserving a constant fraction of a small Bayes prediction advantage is a different assertion.
- Observation sets may change with depth. No single nested sparse subtree across every depth is asserted.
- The environmental theorem concerns a known environment shared within generations, not independent random channel parameters at every edge.

The manuscript gives the full assumptions, proofs, constants, and qualifications for each statement.

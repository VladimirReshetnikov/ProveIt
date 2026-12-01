TWO SCALES OF QUANTUM DECORRELATION
Research manuscript prepared with ChatGPT — December 1, 2026

Start with paper.pdf. Complete editable source is paper.tex + sections/.

MAIN RESULT
-----------
Independent donor recombination picks, for each of n output subsystems,
one of several independent input copies with a fixed probability law p.
For generalized GHZ inputs with rare-branch probability exp(-alpha*n^2),
the paper determines the sharp disappearance of genuine multipartite
entanglement (GME), including a constructive biseparable decomposition.

Let a=max(p), h=-log(a), m=number of entries equal to a, b=h-log(m).
When the donor law is nonuniform, the critical rarity parameter is

    alpha_c = 2*h*log(2)/b.

If the maximum is unique, alpha_c=log(4), independent of the donor bias.
Below this threshold, balanced bipartitions determine entanglement loss.
At and above it, the n one-site bipartitions determine the threshold.
The two real centers are

    tau_B = (alpha*n^2 - 2*(n-1)*log(2))/(n*h),
    tau_E = (alpha*n^2 - 2*log(n))/(n*h+b).

The exact theorem handles integer rounds and vanishing boundary bands;
do not silently round an asymptotic expression to assert an exact finite
death time. The complete two-term formula covers the crossover.

COMPANION RESULTS
-----------------
* Logistic profile for the weighted cut-size contributions.
* Exact criterion for negative partial transpose across every cut.
* Exact three-qubit output that is biseparable yet NPT across all cuts.
* Shannon-entropy Gaussian cutoff for the accepted sharp quantum
  relative-total-correlation coefficient, complete logarithmic tail
  exponents, and tilted-distribution endpoint profiles.
* The same pure rare-GHZ family nearly attains the entropy profile,
  while remaining genuinely entangled at times when the universal
  retained fraction of total correlation is exponentially small in n.

ASSUMPTIONS, PRIORITY, AND SCOPE
------------------------------
The GME theorem is proved directly from the donor-routing definition and
standard finite-dimensional quantum mechanics. The entropy application
uses the exact weighted-donor coefficient imported from the ProveIt
quantum_decorrelation_2026-11-28 packet, pinned in source_manifest.json.
This is the only nonstandard imported theorem used in this manuscript.

The one-coherence X-state separability criterion is known and is credited
to Hashemi Rafsanjani et al. (2012); its required special case is reproved
constructively. Classical recombination, trie asymptotics, and older
GHZ noise results are credited. Candidate novelty is specifically the
sharp donor-recombination entanglement law, maximum-multiplicity effect,
and cut-size phase diagram, not those underlying tools.

A targeted literature search found no matching theorem. This is not a
certification of priority or of breakthrough significance. The paper
has complete written proofs and computational diagnostics, but no
machine-checked Lean formalization or external peer review is claimed.

The rare inputs have extremely small initial entanglement. Exact
persistence does not mean noise-robust or operationally large entanglement.
The multi-copy implementation at t rounds uses r^t original copies.
The asymptotics fix p; uniformity near donor-weight ties is not asserted.

PACKAGE CONTENTS
----------------
paper.pdf, paper.tex, sections/ : complete manuscript and source
code/verify_entanglement.py    : exact rational and high-precision checks
code/gme_three_qubit_certificate.py : independent exact finite certificate
code/entropy_checks.py         : entropy identities and asymptotic diagnostics
code/create_figures.py         : reproducible static figures
results/                      : recorded JSON outputs and validation summary
figures/                      : PDF figures and PNG previews
source_manifest.json          : pinned source provenance and claim map
literature_review.txt         : dated novelty and antecedent comparison
proof_map.txt                 : dependency structure and proof obligations
Makefile, requirements.txt     : build and verification instructions

REPRODUCE
---------
Run from this directory. Python 3.10+ and a standard LaTeX installation
with amsmath, mathtools, lmodern, microtype, graphicx, booktabs, enumitem,
fancyhdr, and hyperref are sufficient.

    python3 -m pip install -r requirements.txt
    make all

For the exact rational checks alone (no third-party Python packages):

    make exact

To rebuild only the already-supplied PDF from its existing figures:

    make pdf

The manuscript contains the proof. Finite numerical checks corroborate
the formulas and are not used as evidence for all n.

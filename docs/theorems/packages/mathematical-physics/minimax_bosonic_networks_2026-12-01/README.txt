EXACT MINIMAX ENTROPY AND CORRELATION IN PASSIVE BOSONIC NETWORKS
===============================================================
Prepared for Vladimir Reshetnikov on December 1, 2026.

Read minimax_bosonic_networks.pdf for the complete theorem statements,
analytic proofs, examples, scope, source attribution, and novelty assessment.
The matching .tex file is the complete editable source, with bibliography.

MAIN RESULT
-----------
For independent finite-energy k-mode source ports with prescribed entropies
s_j = k g(n_j), g(x)=(x+1)log(x+1)-x log x, and a passive port matrix U acting
identically on each internal mode, put B_ij=|U_ij|^2. The exact minimum output
total correlation is

  k [sum_i g((Bn)_i) - sum_j g(n_j)].

Thermal inputs attain all output entropy lower bounds simultaneously for every
U. Complex Fourier mixers and these thermal inputs form an explicit saddle
point with value k [m g(mean(n)) - sum_j g(n_j)].

The paper additionally proves:
* A majorization reduction for all continuous increasing entropy objectives.
* Constructive real-orthogonal synthesis for each specified profile and target.
* Quantitative correlation, deficit, and thermal-calibration bounds.
* A uniform positive performance gap for real mixers in every odd port count.
* Invariance of the exact result under feasible prescribed input energies when
  coherent displacements are allowed.

DEPENDENCY AND RESEARCH STATUS
-----------------------------
The finite-energy two-input entropy photon-number inequality (OpenAI family
273, Theorem 1.1) is accepted, following the user's request to assume the
repository claims correct. Its exact immutable source is in SOURCE_MANIFEST.json.
The other new steps have analytic proofs in the paper. No new Lean proof or
external human peer review is claimed. Internal automated proof reviews are
included in verification/. Numerical checks are supporting evidence only.

Focused searches found no identical combined theorem. This does not certify
historical novelty or justify calling the result an established field-level
breakthrough. Older multi-input entropy bounds, thermal calculations, balanced
beam-splitter results, and classical majorization theory are acknowledged.
No undecidability result is used or produced.

REPRODUCING
-----------
With a standard TeX Live or MiKTeX installation:
  latexmk -pdf minimax_bosonic_networks.tex

With Python 3.10+ and the packages in requirements.txt, from this directory:
  python3 code/verify_scalar_results.py
  python3 code/verify_quantum_examples.py

The first script regenerates the figures and results/scalar_checks.json.
The second script regenerates results/quantum_checks.json, using complete
invariant total-photon sectors. It does not discard photon probability.
Neither script requires network access. Fixed seeds are included.

CONTENTS
--------
minimax_bosonic_networks.tex / .pdf  Complete research note.
code/bosonic_minimax.py             Formula evaluation, real synthesis, and
                                   numerical weighted network design.
code/verify_scalar_results.py       Scalar inequalities and illustrative plots.
code/verify_quantum_examples.py     Finite-support quantum simulations.
results/                           Reproducible JSON records.
figures/                           Standalone PDF and PNG scientific figures.
verification/                      Internal mathematical review and build QA.
SOURCE_MANIFEST.json                Repository pins, primary sources, and scope.
RESEARCH_STATUS.json                Machine-readable claim and validation status.
MANIFEST_SHA256.txt                 Integrity hashes, excluding itself.

IMPORTANT SCOPE
---------------
The model is U tensor I_k, not an arbitrary mode-dependent mk-mode network.
Inputs are independent across ports; internal entanglement is unrestricted.
Total correlation is not entanglement: the extremizing outputs can be separable.
Calibration uses the specified thermal probes and concerns B, not unitary phases.
Thermal states are attaining examples; uniqueness is not asserted.
The code's numerical optimizer is not an exact-arithmetic certificate.

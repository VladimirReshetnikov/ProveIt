# Reconstruction and correlated-bath research

Prepared for Vladimir Reshetnikov · December 1, 2026

This package contains two complete research manuscripts developed from the supplied repositories, accepting their claimed results as requested.

## Papers

1. **Gamma universality and infinite mean observation cost in disordered tree reconstruction**
   - Editable source: disordered_tree_reconstruction.tex
   - Compiled paper: disordered_tree_reconstruction.pdf
   - A universal Gamma law for infinite-boundary information in four-state broadcasting with small generation-shared noise.
   - An independent Gaussian–Gamma law for the full posterior.
   - An exact integrability criterion for repeated-experiment budgets. Reconstruction can hold almost surely while the expected number of repetitions is infinite.
   - Only the specified OpenAI posterior-saving theorem is an essential specialized input. The final proof derives the reconstruction phase directly, without requiring the heterogeneous capacity theorem.

2. **A sharp correlation threshold for communication through thermal qubit baths**
   - Editable source: companion/correlated_baths.tex
   - Compiled paper: companion/correlated_baths.pdf
   - Exact deterministic classical capacity for arbitrary correlated quantum baths with fixed thermal marginals and a total-correlation budget.
   - Sublinear correlation budgets preserve ordinary thermal capacity. A positive limsup of correlation per qubit yields a lower, temperature-independent capacity.
   - At intermediate rates, a fixed positive correlation budget changes optimal worst-case error to exactly order 1/n.
   - The premise is the specified repository theorem on generalized amplitude-damping capacity and its unrestricted finite-block additivity.

## Status

The new statements have full human-readable proofs under the stated accepted input theorems. The proofs received separate internal mathematical reviews; the review notes and finite checks are included.

No matching complete statements were located in the targeted literature and incoming-archive comparisons. This does not certify historical priority or establish that either result resolves a previously named prominent open problem. “Candidate research contribution” is the appropriate novelty status.

There is no new complete Lean or Rocq formalization. The upstream proof-assistant projects were not rebuilt. Symbolic checks verify the specified finite algebra and operator identities, not the infinite probabilistic arguments or the imported theorems.

## Important hypotheses

The reconstruction paper uses a fixed regular tree, four symmetric states, bounded iid environmental increments, and an observer who knows the environment. Its main limit takes infinite depth first and weak disorder second. Subsequent small-drift asymptotics are an additional limit, not an asserted interchange of limits.

The bath paper specifies the exact phases of its local excitation-exchange unitary. The bath is initially independent of the message and encoded signal. Admissible states are specified per blocklength, and may include global nonergodic mixtures. No spatial clustering, mixing, sequential bath-reuse, or local Gibbs-Hamiltonian hypothesis is imposed.

## Reproduction

With a standard TeX Live installation and Python 3.10 or newer:

    python3 -m pip install -r requirements.txt
    bash build.sh

The TeX build uses ordinary pdfLaTeX and standard packages including lmodern, amsmath, amsthm, mathtools, microtype, geometry, booktabs, hyperref, cleveref, fancyhdr, enumitem, and xurl.

Run individual checks:

    python3 code/verify_posterior_algebra.py --output verification/posterior_algebra.json
    python3 code/verify_gamma.py
    python3 companion/verify_correlated_baths.py
    python3 code/make_figures.py

Optional reproducible numerical diagnostic:

    python3 code/simulate_series.py --samples 3000 --horizon 30 --seed 20261201

That diagnostic simulates the exponential random-walk series, not the original posterior recursion. It has finite-horizon and Monte Carlo error. It is not used as proof.

## Files and evidence

- code/: algebra, formula, figure, and optional simulation scripts.
- figures/: standalone PDF and PNG theorem plots.
- tables/: numerical values and simulation summaries.
- verification/: exact-check results, numerical results, and final validation summary.
- reviews/: independent internal mathematical audits and final corrections.
- sources.json: pinned repositories, source identifiers, and bounded novelty-search record.
- companion/sources.json: quantum-channel source details.
- ATTRIBUTION.txt: attribution for the reused posterior coefficient checker.
- SHA256SUMS.txt: checksums of the packaged files.

The two papers are independent. Neither uses ERH, undecidability, or any claimed conclusion of the other.

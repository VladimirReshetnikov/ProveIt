# Two fluctuation theorems from the ProveIt collection

Prepared for Vladimir Reshetnikov, 1 December 2026.

Start with **research_report.pdf**. It contains the six-page overview, the sixteen-page probability paper, and the fifteen-page arithmetic rank paper, with PDF bookmarks. The complete editable LaTeX sources are included.

## Main results

### Critical collisions and density energy

For a random stick-breaking digit measure, let F(t) be the probability that two independent samples from the same random measure differ by less than exp(-t). Write h for the collision entropy of the digit law. For uniform contractions the critical value is h = 1.

The probability paper proves a pathwise approximation, with only logarithmic error, of log F(t) + t by the running maximum of a compensated renewal count. At criticality this gives a functional limit to the running maximum of Brownian motion. When sqrt(T)(h_T - 1) tends to theta, the limit is the running maximum of Brownian motion with drift -theta. The exact renewal envelope and the functional critical limit are also proved for bounded-density contraction laws, with their appropriate normalization.

On the L2 side of the uniform-contraction threshold, h = 1 + epsilon, let f_epsilon be the random density. The paper proves

    epsilon log ||f_epsilon||_2^2  =>  Exponential(rate 2),

and gives a uniform explicit error of order epsilon log(1/epsilon). The mean squared L2 norm is infinite for every positive epsilon, so the limit describes the distribution and quantiles, not the mean. At the critical uniform-contraction law the measure has a density in every Lp, 1 < p < 2, but has no L2 density.

An arithmetic application uses the accepted prime-predecessor Poisson–Dirichlet theorem from the repository's web directory. It gives the critical collision law for explicitly weighted random divisors of (p - 1)^2. The prime-cutoff limit is taken before the fine-scale limit; a simultaneous limit is not claimed.

See Theorems 1.1–1.4, Corollary 5.2, Theorem 8.1, and Corollary 8.2 of `papers/critical_collision_laws.pdf`.

### An invariance principle along multiquadratic field towers

The accepted rank-pattern realization theorem supplies elliptic curves and multiquadratic fields whose twist ranks encode a nonsingular binary quadratic form. Choose a uniform complete subfield flag Q = K_0 < K_1 < ... < K_r, with [K_j:Q] = 2^j. Define

    X_(r,j) = (rank E(K_j) - 2^(j-1)) / 2^(j/2-1).

The rank paper proves that the linearly interpolated cumulative process

    A_r(t) = r^(-1/2) sum_(j <= rt) X_(r,j)

converges in C[0,1] to sqrt(3 + 2 sqrt(2)) times standard Brownian motion, uniformly over all nonsingular quadratic forms and their accepted realizations. The interpolation is between the values at j/r. In particular, the whole-tower sum has a central limit law with variance 3 + 2 sqrt(2).

The proof gives an explicit Markov process retaining the sign of the quadratic Gauss sum, and an entire-prefix total-variation error O(2^(-(r-k)/2)). It includes exact one-level laws, correlation and moment formulas, and uniform moment control near the terminal levels of the flag.

The elliptic curve may vary with the ambient dimension r. The randomness is over flags within a fixed realized field at each r; the theorem does not assert a universal rank distribution for arbitrary elliptic curves or arbitrary number fields.

See Theorems 1.1, 1.2, 2.1, and 9.1 of `papers/arithmetic_rank_flags.pdf`.

## Contents

| File or directory | Purpose |
| --- | --- |
| `research_report.pdf` | Combined 37-page report |
| `overview.tex`, `overview.pdf` | Six-page overview with exact-law figures |
| `papers/critical_collision_laws.tex`, `.pdf` | Probability proofs and arithmetic collision application |
| `papers/arithmetic.tex` | Included arithmetic application source |
| `papers/arithmetic_rank_flags.tex`, `.pdf` | Signed restriction process, arithmetic transfer, and limit theorems |
| `papers/functional_extension.tex` | Included whole-flag functional limit proof |
| `figures/` | PNG and PDF figures of the proved limiting laws |
| `verification/verify_results.py` | Reproducible exact finite checks and limiting-formula calculations |
| `verification/results/verification_results.json` | Recorded successful verification output |
| `review/` | Separate assistant proof-review notes from this research session |
| `sources/manifest.json` | Pinned upstream paths, hashes, roles, and classical references |
| `requirements.txt`, `build.py` | Python dependencies and PDF build script |
| `environment.txt` | Versions used for the supplied build |
| `CHECKSUMS.sha256` | SHA-256 checksums of the distributed files |

## Reproduction

Use Python 3.10 or later and a LaTeX distribution with pdfLaTeX, AMS packages, geometry, booktabs, graphicx, hyperref, Latin Modern, and microtype. The verification script uses exact rational arithmetic for its finite combinatorial checks; mpmath is used for high-precision constants. NumPy, SciPy, and Matplotlib are needed only to regenerate the figures. pypdf merges the compiled papers into the report.

From this directory:

```sh
python3 -m pip install -r requirements.txt
python3 verification/verify_results.py --output verification/results --figures --figure-output figures
python3 build.py
```

The supplied figures already suffice to build the PDFs; regenerating them is optional. The build script runs pdfLaTeX twice per document and then merges the three PDFs. If a container has an installed TeX tree but lacks a generated format, the script creates disposable local support in `.build_support`. It does not download TeX packages. The LaTeX files may also be compiled conventionally, with the working directory set to their containing folder.

The recorded checks enumerate 33,867 quadratic forms in dimensions 0–5, check 19 conditional transition rows, and enumerate 2,897 symplectic ambient subspaces in dimensions 2, 4, and 6. They also verify a rational finite-fragment collision decomposition, periodic stationary probabilities, integer moments through order 24, and the density-energy root asymptotics. These are checks of identities and formulas. The limiting theorems are proved analytically in the papers.

The figures plot exact limiting formulas; they are not empirical observations of elliptic-curve ranks or simulations offered as proofs.

## Sources, dependency assumptions, and novelty

The source snapshot is ProveIt commit

    54e62a54e3b73b6327180eac349e94d11398c9e8

The package catalog and the separate web directory were inspected, and the focused source texts listed in `sources/manifest.json` were read. As requested, their claimed results are accepted. The probability limit theorems have self-contained proofs from their stated probabilistic assumptions and standard limit theorems. The prime-divisor application additionally uses the web prime-predecessor Poisson–Dirichlet result. The elliptic-curve interpretation uses the accepted rank-pattern realization theorem and the usual character decomposition. The finite-field probability arguments are proved in the rank paper.

The proposed advances are the exact critical collision envelope and its functional law, the quantitative density-energy limit, and the signed restriction process with an invariance principle for the full arithmetic flag. The papers distinguish these from classical results used in their proofs. In particular, Brownian reflection formulas, queue heavy-traffic asymptotics, alternating-matrix corank laws, and the Poonen–Rains parity-conditioned moment phenomenon are credited as predecessors, not claimed as discoveries here.

Novelty is stated relative to the inspected collection and a focused literature comparison. This is not an exhaustive historical-priority certification. The review notes are separate assistant mathematical reads within the same session, not external peer review. No Lean, Isabelle, or other proof-assistant verification is claimed.

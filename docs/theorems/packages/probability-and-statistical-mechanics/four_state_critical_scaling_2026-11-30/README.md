# Four-state tree broadcasting: finite-size Gaussian laws

Research manuscript prepared for Vladimir Reshetnikov, November 30, 2026.

## Result

For a fixed regular d-ary tree, the symmetric four-state channel has
transition probabilities

    P_lambda(j | i) = lambda * 1{i=j} + (1-lambda)/4.

The root is uniform. All depth-N spins are observed through independent
terminal channels P_eta_N. In the joint window

    d * lambda_N^2 = 1 + alpha/N,
    3 * sqrt(N) * eta_N^2 -> b in (0, infinity],

the posterior quadratic information m_N = 4 E|p_N-u|^2 satisfies

    sqrt(N) * m_N -> rho_d(alpha,b),
    rho_d(alpha,b)^(-2)
      = exp(-2*alpha)/b^2
        + kappa_d * (1-exp(-2*alpha))/alpha,
    kappa_d = (d-1)*(7*d + 36*sqrt(d) + 7)/(27*d^2).

At alpha=0 the second term is 2*kappa_d; for b=infinity the first is zero.
The full posterior has an explicit Gaussian limit after multiplication by
N^(1/4). The paper also proves exact leading constants for guessing
success, total variation, and mutual information.

For k independent full broadcasts sharing one hidden root, optimal
success has an explicit Gaussian limit at k of order sqrt(N). At
vanishing target error epsilon_N, the exact asymptotic required count is

    (3/rho_d(alpha,b) + o(1)) * sqrt(N) * log(1/epsilon_N).

Each repetition observes all d^N leaves, with fresh edge and terminal
randomness. This is not a statement about sampling k leaves from one tree.

## Mathematical status

The accepted external premise is Proposition 3.2 (closure and moment
saving) in the OpenAI four-state Potts threshold manuscript, at commit
3344da59991ed94f9ba711217b29c1d760badfa6. The supplied repositories'
claimed results are accepted as requested; their builds were not rerun.

The new paper contains the full extension proof. Its low-order algebra
has exact symbolic checks, and its analytic argument received internal
proof review. It has not been checked in Lean or another proof assistant.
The cubic coefficient has prior antecedents in Mossel--Sly--Sohn.
The targeted literature search found no matching full two-parameter
finite-depth result, but does not certify historical priority or establish
the work's reception as a major breakthrough.

## Contents

- four_state_critical_scaling.pdf: compiled manuscript.
- main.tex and 01_results.tex through 06_scope_references.tex: complete
  editable LaTeX source; compile main.tex with the other files alongside it.
- code/verify_algebra.py: exact SymPy coefficient checks.
- code/numerics.py: deterministic quadrature, formula tables, and figures.
- requirements.txt: exact Python package versions used for these checks.
- figures/: publication figures in PDF and PNG.
- tables/: critical constants and exact limiting repetition targets.
- verification/: machine-readable algebra, numerics, and document checks.
- notes/novelty_audit.txt: source comparison and novelty limitations.
- sources.json: pinned mathematical sources and repository-inspection scope.
- MANIFEST.sha256: checksums of delivered files.

## Rebuild

With a working TeX Live or equivalent installation including latexmk,
Latin Modern, AMS packages, microtype, fancyhdr, aliascnt, and cleveref:

    bash build.sh

To reproduce the exact algebra:

    python3 code/verify_algebra.py

To regenerate the numerical tables and figures:

    python3 code/numerics.py

The Python dependencies are SymPy, NumPy, SciPy, and Matplotlib. Versions
actually used are recorded in verification/algebra.json and
verification/numerics.json, and pinned in requirements.txt. The figures evaluate theorem formulas; they
are not Monte Carlo simulations.

The algebra script verifies finite polynomial identities. It does not
replace the paper's proofs of remainder bounds, uniformity, Gaussian
convergence, or the error exponent. In particular, the exact error exponent
is proved separately from the central limit theorem.

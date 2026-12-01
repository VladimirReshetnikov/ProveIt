# Optimal Generic Information from Discrete Logarithms

## Research result

This archive contains a complete proof manuscript, its LaTeX source, reproducible finite checks, numerical illustrations, source provenance, an AI audit record, and a formalization roadmap.

The main result identifies the entire asymptotic curve of optimal Shannon information obtainable by classical generic discrete-logarithm algorithms. For every integer group order N, the curve is uniformly approximated in L1 by the logarithmic mass of prime-power components whose underlying prime is below the square of the query budget. The proof supplies explicit finite-order constants.

Taking Theorem 1.1 of the OpenAI preprint **The Poisson–Dirichlet law for prime predecessors** as an accepted arithmetic input gives a limiting random curve when N = p − 1 and p is uniformly sampled among primes up to x. At query exponent t = 1/3, its law has:

- An atom at full information of mass 1 + log(2/3) = 0.5945348918918356…
- Continuous density 1/(1 − r) on 0 < r < 1/3.
- No probability between 1/3 and 1.
- Mean 2/3 and variance 1/6.

A separate proof gives the same asymptotic prime density for zero-error full recovery within the exact integer query budget. This assertion is not inferred merely from weak convergence of the information law.

The paper also proves all marginal distributions, an explicit covariance kernel, an integrated-information limit with variance 1/96, and an iterated small-budget limit.

## Status and mathematical boundary

This is a candidate research contribution, not a certification of historical novelty or breakthrough status. Classical Pohlig–Hellman recovery, generic-group collision arguments, and Poisson–Dirichlet probability identities are credited. The proposed contribution is their synthesis into a transcript-simulation theorem, a uniform whole optimal-information-curve theorem, and its random-prime operational law.

The recent OpenAI arithmetic theorem is assumed correct at the user's instruction. The finite-order results do not use it. Anthropic's formal-math repository and AxiomMath's erh-totally-real repository were inspected; neither is a logical premise of the chosen result.

The model uses a known factored cyclic-group order, a uniform secret, a fresh random injective encoding, and classical addition/subtraction queries on previously received handles. Equality tests and ordinary classical calculations are free. Preprocessing group queries count toward the budget. Encoding-dependent advice, fresh guessed handles, and quantum queries are excluded. Bounds concern group-query complexity, not bit complexity or non-generic finite-field algorithms.

There is no Lean-verified proof in this archive. The included formalization plan is a roadmap only. Independent AI review and finite computations supplement the written mathematical proofs; they do not replace them.

## Files

| File or directory | Purpose |
| --- | --- |
| generic_information_law.pdf | Typeset proof manuscript |
| generic_information_law.tex | Complete editable LaTeX source, including bibliography |
| code/check_generic_model.py | Independent exact finite-model checks |
| code/explore_information_law.py | Independent recovery checks, seeded probability simulations, prime profiles, and figures |
| checks/generic_model.json | Recorded finite-model verification results |
| checks/proof_audit.md | Independent AI mathematical audit record and limitations |
| checks/render_validation.json | PDF compilation and visual-review record |
| data/ | CSV summaries and the full numerical validation JSON |
| figures/ | Three figures, each in PDF, SVG, and PNG |
| provenance.json | Exact repository commits, source paths, blob identifiers, and classical references |
| formalization_plan.md | Proposed proof-assistant dependency structure and trust boundary |
| requirements.txt | Versions of Python numerical libraries used |
| build.sh | Standard LaTeX build command |
| SHA256SUMS | Integrity hashes of the archive payload |

## Build the manuscript

Use a working TeX Live or comparable LaTeX installation with pdfLaTeX and the standard packages listed in the source, including Latin Modern, microtype, AMS packages, geometry, xurl, hyperref, fancyhdr, and enumitem. Pre-generated PDF figures are included, so building the manuscript requires no Python run or network access.

From the extracted archive directory:

~~~bash
sh build.sh
~~~

The script uses latexmk if installed, otherwise runs pdfLaTeX three times. Python is unnecessary for this step. Bibliographic entries are embedded in the LaTeX source.

## Reproduce the finite checks

Python 3.12.14 was used. The first program uses only the Python standard library:

~~~bash
python code/check_generic_model.py --output checks/generic_model.json
~~~

Recorded results:

- 707,136 nontrivial affine congruences for moduli 2 through 128.
- 205,775 exponent–strategy transcript cases, including adaptive strategies.
- 16 strategy cases with the nontrivial collision ceiling at most 1/2.
- All 5,685 secrets in 17 prime-power recovery cases.
- A dedicated N = 2 · 257² case checking the sharp 1/257 collision probability.

These transcript tests use strategies that inspect handle equality only. Their canonical-label representations therefore preserve the tested information. The manuscript's proof covers the larger model in which algorithms may process the actual random labels.

## Reproduce the illustrations

Install the recorded numerical dependencies and run:

~~~bash
python -m pip install -r requirements.txt
python code/explore_information_law.py --samples 200000 --prime-limit 1000000
~~~

The program uses fixed seeds in its source. It independently checks 18,684 Pohlig–Hellman instances and 73,750 affine congruences. It regenerates the data and all three figures.

The recorded simulation gives full-information mass 0.59494 at t = 1/3, compared with the analytic value 0.5945348919…. The largest observed absolute covariance discrepancy is about 0.0002101. These are Monte Carlo illustrations, not proof tests or prime-limit convergence-rate estimates.

The residual stick mass is bounded by 10^−14 per simulated partition. The residual truncation bound for quadratic area is 5 · 10^−29 in exact arithmetic; it does not cover floating-point rounding in moment calculations.

The finite-prime curves are arithmetic staircases G_N. They are not numerically optimized information curves F_N. Visible finite-size bias is retained.

Two distinct area quantities are labeled explicitly:

- Recovered area: integral F(t) dt = (1 − sum V_j²)/2.
- Unrecovered area: integral (1 − F(t)) dt = sum V_j²/2.

Both have mean 1/4 and variance 1/96, but they are not the same random variable.

## Integrity

From the extracted archive directory, verify the payload with:

~~~bash
sha256sum -c SHA256SUMS
~~~

The checksums describe the supplied files. Rebuilding the PDF or regenerating figures can change metadata and therefore their byte hashes without changing mathematical content.

## Source input

The accepted theorem is pinned to OpenAI commit:

3344da59991ed94f9ba711217b29c1d760badfa6

[Exact statement source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/build/sections/01-introduction.tex).

The theorem concerns uniform primes, prime factors with multiplicity, and normalization by log(p − 1). No quantitative convergence rate or moving-threshold uniformity is assumed. Full source metadata and classical references are recorded in provenance.json and the manuscript.

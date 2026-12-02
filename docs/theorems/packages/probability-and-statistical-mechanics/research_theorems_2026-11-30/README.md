# Two research results from the supplied AI-assisted mathematics repositories

Prepared for Vladimir Reshetnikov — November 30, 2026.

## Start here

This archive contains two complete mathematical research notes, their LaTeX
sources and compiled PDFs, executable exact-arithmetic checks, and source pins.
The new proofs are human-readable mathematical proofs. They have received
separate internal mathematical review, but not external peer review. Global
novelty and the label “breakthrough” are not certified by the literature search.

| Paper | Main result | Dependency |
| --- | --- | --- |
| `thermal_degrees/thermal_degrees.pdf` | A fixed-mode degree-seven polynomial family realizes every computably enumerable Turing degree in its partition function at every positive computable inverse temperature, with the same known vacuum, energy-level set, and unit gap. | The single-fold Diophantine theorem in `openai/math`, accepted as requested. |
| `causal_lattice/causal_lattice.pdf` | Every integer-coefficient acyclic linear model with positive uncorrelated error variances is uniquely determined by its covariance. Rational instances can be recognized and recovered with O(n^3) rational operations and polynomial bit complexity. | The classical causal theorem has a self-contained proof. The Anthropic lattice viewpoint motivated it; a separate quantum unmixing corollary uses the source theorem. |

The first paper is 11 pages; the companion is 9 pages.

## 1. Thermal degree realization

From the single-fold theorem, a fixed sum of squared quadratic constraints
Q(e,a,y) has one complete natural-number witness exactly when a belongs to W_e.
Put L=a+sum(y), and use the occupation polynomial

    h(e;s,a,y) = (s-1)^2 L + s^2 [4(a+1) + (1+L)Q(e,a,y)].

It has total degree at most seven. The nonexceptional states satisfy h >= s+L;
the unique exceptional state for each a in W_e has energy 4(a+1). Therefore

    Z_e(beta) = computable_background + sum_{a in W_e} exp(-4 beta(a+1)).

The positive-mass lemma proves that the total determines membership in W_e,
and a membership oracle computes the total using an explicit geometric tail.
This gives equality of Turing degrees. A one-mode vacuum projection has a
thermal expectation of the same degree. All systems have spectrum N_0 as a
set; their finite energy multiplicities carry the information.

Further proved results include bounded computable diagonal perturbation
robustness, a sharp occupation-moment obstruction, and restoration of
computability by any positive computable occupation penalty mu*N.

Important limits:

- Noncomputability is stated for every **computable** positive inverse
  temperature. Trace finiteness and the occupation-divergence theorem cover
  every real positive inverse temperature.
- Noncomputable instances necessarily have infinite mean total occupation,
  although every moment of the Hamiltonian's own energy is finite.
- The universal polynomial's numerical coefficient list and numerical mode
  count are not displayed in the source theorem and are not fabricated here.
  The degree-seven bound and construction are explicit existence results.
- The code checks a decidable square-number surrogate, not the universal
  halting instance. It does not numerically prove uncomputability.
- The new theorem has not been formalized or compiled in Lean. A clearly
  labeled formalization plan is included.

## 2. Integer coefficients and causal discovery

For X=B X+epsilon with acyclic integer B and positive diagonal noise covariance,
the key criterion is

    r is a root  <=>  Sigma[i,r] / Sigma[r,r] is an integer for every i.

Schur elimination preserves the model and permits exact reconstruction of all
coefficients. The theorem allows unequal Gaussian noise variances and exact
path cancellations. It does not require faithfulness.

The paper additionally proves a sharp normalized product-variance gap of
1+1/kappa between the correct integer source basis and every wrong unimodular
basis, and derives explicit covariance-perturbation and sampling guarantees.

Important limits:

- Integrality is an actual structural assumption in fixed measurement units.
  Allowing arbitrary rational coefficients already destroys identifiability.
- The polynomial-time theorem concerns exact rational covariance. A separate
  rounding theorem handles samples when a covariance denominator is known.
- The general noisy maximum-likelihood separation theorem does not provide
  an efficient optimizer for arbitrary noisy data.
- No quantum implementation or new Lean formalization is claimed.

## Contents

    README.md
    build.sh
    source_manifest.json
    verification_summary.txt
    SHA256SUMS.txt
    thermal_degrees/
        thermal_degrees.tex
        thermal_degrees.pdf
        verify_thermal.py
        verification_results.json
        formalization_plan.txt
        source_manifest.json
    causal_lattice/
        causal_lattice.tex
        causal_lattice.pdf
        verify_examples.py
        verification.json
        source_manifest.json
        README.md

## Reproduce the checks

Python 3 and its standard library are sufficient:

    python3 thermal_degrees/verify_thermal.py
    python3 causal_lattice/verify_examples.py

To rebuild both PDFs with a standard TeX Live or MiKTeX installation, run:

    sh build.sh

The script runs the checks, then runs pdflatex three times for each paper.
The packages are ordinary LaTeX packages (amsmath, amsthm, amssymb, mathtools,
booktabs, enumitem, microtype, geometry, hyperref, fancyhdr, lmodern, needspace).
No network access or repository checkout is needed to read or verify the
delivered results. Rebuilding the imported source formalizations is a separate
task and was not performed for this archive.

## Source scope and novelty

All claimed repository results were accepted as premises, as instructed.
The main source theorem and the auxiliary lattice theorem are identified by
commit and declaration in the source manifests. AxiomMath's totally real/CM
ERH repository was examined, but it is not a dependency of either new proof.
Its stated field and character scope is not silently extended to arbitrary
number fields.

The papers cite the closest primary literature located and distinguish their
new derivations from imported statements and established background. The
thermal paper does not claim that noncomputable thermodynamics itself is new;
the proposed contribution is its precise fixed-mode polynomial realization
and the combined classification, robustness, and regularization theorems.

SHA256SUMS.txt records the delivered files, excluding itself.

# Critical intersections of random stick sums

Research manuscript prepared for Vladimir Reshetnikov, December 1, 2026.

Start with **critical_stick_intersections.pdf**. The complete editable
manuscript is **critical_stick_intersections.tex**, together with the
files in **sections/**. The supplied vector figures are in **figures/**.

## Main mathematical outcome

For independent GEM(theta_i) stick sequences, let K_i be the compact set
of all sums obtained by assigning each stick a digit in a fixed finite
alphabet A contained in [0,1] and containing 0 and 1. Put

    d_i = min(1, theta_i log |A|)
    D   = sum_i d_i - (k - 1).

The manuscript proves the following classification:

- If D <= 0, the exact intersection is A almost surely. The equality
  case closes an explicitly unresolved boundary in the supplied
  common_divisor_exponents source package.
- If D > 0, the intersection has Hausdorff dimension D in every
  available one-sided neighborhood of every digit in A.
- If D > 0 and at least one theta_i log |A| <= 1, its D-dimensional
  Hausdorff measure is zero. An explicit family of larger gauges is
  also proved null.
- Positive Lebesgue measure occurs exactly when every
  theta_i log |A| > 1, and then occurs locally at every digit.
- At D = 0, approximate common points a fixed positive distance from A
  occur with probability O(1/sqrt(log(1/epsilon))).

Two applications are developed in full.

1. **Prime predecessor powers.** Using the accepted Poisson–Dirichlet
   theorem in the repository's web/OpenAI family 011, the limiting
   common normalized divisor-exponent set of four or more independent
   prime predecessors consists of the endpoints. After squaring each
   predecessor, it has positive Lebesgue measure for every fixed
   number of samples. The finite arithmetic statement uses separated
   approximate exponent windows in an explicitly stated order of limits.
2. **Ewens permutations.** At the critical mixed-parameter balance,
   the probability of any common macroscopic invariant size is
   O(1/sqrt(log n)). In the unsaturated critical case the expected
   number of tuples of invariant subsets nevertheless diverges as
   n^((k-1)(1/log 2-1)). The paper proves an explicit finite-sample
   coupling and the exact expectation identity.

There are also extensions to unequal alphabets and to countably many
independent sets. In the strictly positive-measure regime every finite
intersection is large, while the countable intersection is exactly A.

## Contents

| Path | Purpose |
|---|---|
| critical_stick_intersections.pdf | Complete typeset paper |
| critical_stick_intersections.tex | Main LaTeX source |
| sections/ | All proof sections and bibliography |
| figures/ | Standalone PDF and PNG figures |
| code/ | Reproduction programs, build script, dependency versions |
| data/ | Recorded exact checks and seeded experiment results |
| source_manifest.json | Pinned upstream sources and content hashes |
| proof_dependencies.md | Logical dependency and scope guide |
| verification/ | Mathematical review, computation, and PDF checks |
| SHA256SUMS.txt | Checksums of the deliverable files |

## Build and reproduce

With a complete TeX Live installation:

    make pdf

Alternatively, the included offline script also works when installed
TeX sources and fonts are present but generated formats are missing:

    bash code/build_pdf.sh

It performs three pdfLaTeX passes, uses no network, and disables shell
escape. No BibTeX run is needed. The PDF figures are already included.

To rerun the calculations and regenerate figures:

    python3 -m pip install -r code/requirements.txt
    python3 code/check_algebra.py
    python3 code/verify_ewens.py --trials 2000
    python3 code/make_figures.py

Detailed versions, sampling law, seed, and distinctions between exact
arithmetic and floating-point diagnostics are in code/README.md and
verification/computational_status.md.

## Provenance and status

The ProveIt source snapshot is commit
102645a403590ae717752071c17419bd54209d16. Both the theorem-package
catalogue and the web catalogue were inspected. The investigation
focused on the stated source packages and primary comparison literature;
it was not an exhaustive audit of all catalogued manuscripts.

The new results have complete human-readable proofs in the paper.
The supplied arithmetic input is accepted as requested. Classical
single-set, slicing, LIL, and paintbox results are credited; ingredients
already present in the source are not presented as newly discovered.
Global priority is not certified.

Separate AI mathematical reviews and finite computations are recorded.
There is no proof-assistant certificate or claim of independent human
refereeing. verification/formalization_plan.md specifies possible modules
for future formalization; it is a plan, not a formal proof.

The avoidance bounds are upper bounds without matching lower bounds.
The larger-gauge theorem does not identify an exact gauge. The arithmetic
application gives no effective rate in the prime cutoff and no claim
of exact finite-cutoff equality of nontrivial divisor logarithms.

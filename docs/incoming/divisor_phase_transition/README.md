# A singular-to-absolutely-continuous transition for logarithmic divisors of consecutive integers

Research note, 30 November 2026.

## Contents

- `divisor_phase_transition.tex` — complete LaTeX manuscript, with theorem statements, proofs, bibliography, dependency and scope discussion.
- `divisor_phase_transition.pdf` — compiled 10-page manuscript.
- `check_divisors.py` — standalone Python 3 finite sanity checks and exploratory coverage computations.
- `coverage_experiment.csv` — the recorded sample means from the default run.
- `checks.txt` — captured standard output of the run.
- `proof_audit.md` — proof dependency, source provenance, and verification limitations.

## Reproduction

From the extracted directory:

```
pdflatex -interaction=nonstopmode -halt-on-error divisor_phase_transition.tex
pdflatex -interaction=nonstopmode -halt-on-error divisor_phase_transition.tex
python3 check_divisors.py
```

The numerical script uses the standard library only. Its default seed is 20261130. It samples 40 pairs of independent GEM(1) partitions truncated to eight sticks each and 1,200 integers at each of two cutoffs. The two GEM columns are lower and upper bounds on the coverage of the full infinite-stick realization at each fixed radius, averaged over the sampled prefixes (subject to floating-point roundoff). They are not confidence intervals or rigorous population estimates. Integer rows estimate coverage by all divisors at the finite cutoffs. The computation verifies exact integer divisor identities for n=2 through 400. It does not establish convergence, Hausdorff dimension, or absolute continuity; those are proved analytically in the manuscript.

## Status

The arithmetic conclusions take the recent mixed-decorrelation proposition from OpenAI Math family 012 as a hypothesis, following the request to assume the repository results are correct. The random-geometric parts do not depend on that hypothesis. The new arguments have not been formalized in Lean or independently peer reviewed. The targeted related-work search is not a proof of world-first priority. No rate for the shrinking power window, positive-measure support having interior, or absolute continuity at finite n is asserted.

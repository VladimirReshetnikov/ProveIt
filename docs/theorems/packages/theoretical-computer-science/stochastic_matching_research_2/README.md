# Stochastic Matching on Almost-Acyclic Graphs

Research note — 2 December 2026.

## Files

- `paper.tex`: self-contained LaTeX manuscript, with explicit imported assumptions, proofs, source links, and limitations.
- `paper.pdf`: compiled manuscript (10 pages).
- `verify.py`: Python 3 standard-library-only finite regression tests of the reductions and approximation identities.
- `verification.txt`: output of the executed tests.
- `sources.md`: source inventory and scope of the review.
- `SHA256SUMS`: checksums of the above files.

## Rebuild and verify

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
sha256sum -c SHA256SUMS   # check the original delivered bytes before rebuilding
```

The tests exhaust all possible data-edge realizations for n=1,2,3 in the complete bipartite host with a universal vertex and pendant leaf, checking both leaf-edge states and the degree-splitting/subdivision identities. Other tests compare the reliability coefficient with the permanent, truncated expected cardinality and pendant sensitivity with exhaustive enumeration, and interior interpolation with direct evaluation. The test code prioritizes simplicity and tiny exact examples; it is not the asymptotically optimized implementation in the proof (in particular it scans small host edge lists and uses exact rational arithmetic). No Lean proof was attempted.

## Main conclusions

Given AF-V01, expected maximum matching size and its single pendant-edge probability derivative on fixed subcubic bipartite graphs require exp(Omega((log N)^(4/3))) gates in the specified fixed-fan-in exact smooth model, even on graphs of girth Omega(N^alpha) for each fixed alpha<1 and with probabilities restricted to any open subbox of (0,1)^E. Another construction has girth N^(1-o(1)) and lower bound exp(Omega((log N)^(8/7))). A deterministic one-sided relative FPTAS and a local one-sided additive approximation for the derivative follow from exponential component tails. Exact rational evaluation is #P-hard by a polynomial Turing reduction in the polynomial-size construction, without AF-V01. Maximum degree two is polynomially tractable. OpenAI 120.1 separately implies an almost-linear randomized approximation with concentration.

The imported theorem is assumed correct as requested, not independently validated. Novelty is a candidate based on a targeted, nonexhaustive review. No priority claim, formal verification claim, general Boolean lower bound, homogeneous-probability hardness claim, or uniformly bounded accuracy exponent as b approaches 1 is made. No repository changes were made.

# Programmable complex-temperature singularities

Research note, December 1, 2026. The archive contains the LaTeX manuscript (`paper.tex`), compiled PDF (`paper.pdf`), exact rational-arithmetic demonstration (`verify.py`), its recorded output (`verification.json`), and `build.sh`.

## Main contribution
Under OpenAI family 242 (single-fold Diophantine representations), use the controlled multiplicity compiler in ProveIt's `hagedorn_threshold_research` to realize precisely every conjugation-invariant, halting-oracle-effectively closed subset of the unit circle containing 1 as the singularity set of a normalized oscillator partition function. The temperature threshold is always log 2; all boundary energy moments and the equilibrium state are computable. Natural-boundary and fixed-point singularity testing are Pi^0_2-complete; a single model encodes INF at explicit rational unit points.

## Reproduce
Run `python3 verify.py` (standard library, exact fractions). Run `sh build.sh` with a standard LaTeX distribution. The verification script tests finite stage derivative bounds, persistence, coefficient positivity, rational rounding, and a toy dyadic-prefix construction. It does not formally verify the infinite proofs. The paper is a mathematical argument; the Diophantine polynomial and dimension are existential under the supplied input, not numerically instantiated. No Lean formalization is claimed.

## Source scope
Both `docs/theorems/README.md` and `docs/theorems/web/README.md` were retrieved. Detailed reading focused on OpenAI 242.1, the controlled multiplicity compiler and programmable Hagedorn temperatures. Source links and the retrieved blob identifiers of the main dependencies appear in the paper. Not every package/manuscript was independently read or checked. The extension is proposed as new relative to the consulted statements; historical priority is not certified.

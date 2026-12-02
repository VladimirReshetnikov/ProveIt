# The three-player threshold for rational symmetric Nash equilibria

**Research note, December 1, 2026.**

## Result

An explicit polynomial-time construction turns any finite list of quadratic equations over the rationals into an anonymous three-player common-payoff game. It has a rational symmetric Nash equilibrium if and only if the quadratic system has a rational solution. All rational symmetric equilibria are fully mixed, arbitrarily close to the uniform distribution, and have expected common payoff exactly 1/2. Every game in the family has a supplied real equilibrium over Q(sqrt(2)), independent of the input equation coefficients.

Taking the ProveIt web catalog's OpenAI family 004 as a premise, the rational symmetric existence problem is undecidable of Turing degree 0'. The player threshold is sharp: rational two-player anonymous common-payoff games always have rational symmetric equilibria. This reduces the player count of the catalog's four-player result. The present construction does not prove that all *real* symmetric equilibria are interior or that the rational equilibria globally maximize diagonal welfare.

The main reduction is unconditional. The undecidability and Turing-degree conclusion assumes the catalogued arithmetic results as requested. The fractal-locus corollary separately assumes the stronger arithmetic premise of the prior fractal result. Historical novelty is not guaranteed; no Lean formalization is included. The theorem concerns symmetric profiles, not arbitrary Nash equilibria; a finite common-payoff game always has a pure (possibly asymmetric) equilibrium.

## Contents

- `paper.tex`, `paper.pdf`: complete mathematical proof, dependencies, sharpness, marked universality, limitations, and further questions.
- `compile_game.py`: standard-library Python exact rational sparse polynomial compiler, tensor polarization, equilibrium verification, and regression tests; no external packages.
- `examples/soluble.json`: exact game tensor for y-2=0, with a rational symmetric equilibrium.
- `examples/insoluble.json`: exact game tensor for y^2+1=0. The theorem certifies absence of rational symmetric equilibria. A real equilibrium is supplied by the common witness rule.
- `verification.txt`: actual output of running the tests.
- `source_ledger.json`: catalog sources inspected, with Git blob SHAs where available.
- `SHA256SUMS`: integrity hashes of all deliverables other than itself.

The JSON tensor stores one row `[i,j,k,payoff]` for each unordered triple of zero-based actions; all permutations have the listed rational payoff. Fractions are exact strings.

## Reproduction

Run `python3 compile_game.py --out examples` from this directory. The examples use 21 actions each, and the script checks all 1,771 unordered pure-outcome payoffs of each tensor. It tests the guard gradient identities as polynomial identities, the homogeneous Euler identity, a known rational solution, exact stationarity in Q(sqrt(2)) for both examples, and a finite set of balance and support inequalities. These checks do not constitute a formal proof of the universal theorem or exhaustive absence-of-equilibrium enumeration.

To rebuild the paper, run `pdflatex -halt-on-error paper.tex` three times (standard TeX Live math packages). The compiled PDF has been rendered for layout inspection.

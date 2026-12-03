# The three-player threshold for rational symmetric Nash equilibria

Research package, December 1, 2026. Begin with `paper.pdf` (9 pages), or `paper.tex` for the full source.

## Results

The compiler takes arbitrary finite lists of rational quadratic feasibility equations to rational three-player anonymous identical-payoff games. The exact rational symmetric equilibrium set maps onto the rational solution set, with infinite fibers. All rational equilibria have full support and are relatively arbitrarily close to uniform; every real symmetric equilibrium lies in a small total-variation ball and has support on almost all actions. An explicit coefficient-independent real algebraic symmetric equilibrium is provided. Rational equilibria attain a known rational payoff, but not the global symmetric welfare maximum.

Accepting the catalogued H10(Q) result and its degree refinement, this gives undecidability of Turing degree 0' and proves the sharp player-count threshold (two-player symmetric rational games always have a rational symmetric equilibrium). The marked projection theorem preserves closures. Under the additional integer-definability theorem cited by the octic package, fixed-action-count many-one halting completeness and a single game with continuum-many connected components in its rational-equilibrium closure follow. These last two corollaries do not follow from H10(Q) undecidability alone.

The new cubic gate uses the classical Fermat area-one obstruction and a protected block of actions, not the earlier quartic gate. A separate theorem shows that the stronger four-player promises of all-real interiority, global rational welfare maximization, and infinite rational fibers cannot all be simultaneously retained in degree three. The new reduction leaves open undecidability with all real symmetric equilibria fully mixed alone. It addresses symmetric, not arbitrary, equilibria. No peer-reviewed status or worldwide priority is claimed; the external inputs are accepted as requested and were not independently verified. The proofs are human-readable, not Lean-checked.

## Reproduction

Python 3.10+ (standard library only):

```sh
python3 code/verify.py
python3 code/compiler.py code/linear_yes.json --output /tmp/game.json
# Optional (potentially large): explicitly enumerate the entire symmetric tensor
python3 code/compiler.py code/linear_yes.json --output /tmp/game.json --tensor /tmp/tensor.jsonl
```

The compiled JSON contains a sparse affine-coordinate cubic potential, scaling parameters, all residuals, and an exact quadratic-field witness. `compiler.payoff(game, (i,j,k))` computes a rational tensor entry for any pure profile; the optional tensor export uses multiset indices, one entry per sorted triple, and is not necessary to specify the game. The included examples use the compact representation rather than expanded large tensors. Inputs are lists of `[integer coefficient, exponent vector]` pairs; exponents are nonnegative integers summing to at most two. `marker_count` marks the first source variables and requires the caller's norm-at-most-1/4 promise. `epsilon` and `eta` are rational strings. Affine coordinate index 0 is the gate-block mass deviation; indices 1 through d are variable-block deviations; the remaining entries are triples (a,u,b). All indices in the code and JSON are zero-based. `Q(sqrt(2))` entries `[a,b]` denote `a+b*sqrt(2)`.

The script verifies the symbolic gate derivatives, scale certificates, exact real witnesses, rational witnesses for two soluble examples, explicit higher-welfare profiles, sampled exact directional inequalities, and the polarized payoff/deviation identity. The example `square_root_no` is insoluble by the elementary irrationality of sqrt(2), not by a bounded search. The finite tests are not a proof of the universal result; the mathematical proof is in the paper. The implementation does not decide rational feasibility or compute a numerical universal fixed action count.

Rebuild the PDF:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

`source_manifest.json` records the inspected repository files and dependencies. `SHA256SUMS` records archive integrity. No GitHub repository files were modified.

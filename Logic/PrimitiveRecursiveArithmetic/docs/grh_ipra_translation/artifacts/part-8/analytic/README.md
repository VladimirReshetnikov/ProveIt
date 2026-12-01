# The Jacobi detector and finite-height coverage

The authoritative statements and proofs are the two sections in `analytic.tex`. The two Lean modules construct iPRA object derivations. The resulting mathematical proofs of the interval theorem and the strip are written out in the report. The kernel logs cover the named arithmetic rules and the three prime-specific Gram identities.

## Reproduction

From this directory run the two sample checks with standard Python, without optimization.

```sh
python3 -B replay.py
python3 -B complex_disks.py
```

The first also reconstructs the three Legendre Gram identities from the generator and checks that the packaged Lean source agrees. To create more prime instances, call `python3 generate_gram.py OUTPUT.lean 3 5 7 11` and check the result in Lean. To regenerate the complex disk records, run `python3 -B complex_disks.py --write`.

In a ProveIt root checkout at commit `36001bdd36a7aa5049c0b7f52f94b26bd45cdd8c`, using its dependencies and Lean 4.32.0, set `kit` to the absolute path of this directory and run

```sh
lake build IPRADerivations.Core.CommonLemmas:olean IPRADerivations.Core.BoundedSums:olean
lake env lean "$kit/FiniteCauchy.lean"
lake env lean "$kit/LegendreGram.lean"
```

The source comparison uses `Lean/grh/src/Lib/Analytic/QuadraticTwist.lean` within the GRH subtree and the translation's `chapters/analytic.tex`. The seventh addendum's `nonreal.tex` supplies the local Euler inequality and real-axis common collar. Its `simultaneous.tex` supplies the group-algebra certificate criterion.

# Disk certificate replay

Run `python3 finite/replay.py` from the archive root to compile both Lean modules
and run the standalone rational regression suite. Set `LEAN` to the Lean 4.32.0
executable if it is not on PATH. The native adapter is bundled at
`native/kernel/ClosedAdapter.lean`. The script creates its build products in a
temporary directory and audits the imports of the new theorems.

The reference code for the unary Dirichlet disk certificate is the
[original directory at the inspected revision](https://github.com/VladimirReshetnikov/ProveIt/tree/ccf0d9a5882726d5aa249585711ced3ee9b2c26b/Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/code/disk).
Set the absolute directory of that checkout as follows.

```sh
ref=/path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/code/disk
python3 finite/disk_descent.py --reference-dir "$ref" --code 0 --eps 1/4
```

The example prints `None` because the actual original checker rejects code zero.
For a decoded and accepted original code the wrapper passes *its* character table
and modulus to `attachment_evaluator.evaluate` on the dyadic polar mesh,
including the original center and radius. It returns a Gaussian rational in
the original half-plane, together with the fresh sample count, outer index
(or None on an early small boundary sample), and the grid side length.
No accepted off-critical Dirichlet disk is known to these tests. The default
tests establish expected outputs for elementary polynomial examples whose
values can be computed exactly. The universal guarantees are in the report
and the two levels of proofs described there.

Z0/Z3 boundary calculation, Python 3.10 or later, standard library only

  python3 sturm_boxes.py --quick
  python3 sturm_boxes.py

Run without -O; assert statements enforce exact comparisons. The quick mode
checks three ordinate cells of the zeta factor, in both horizontal ranges.
The full mode recomputes every model and prints the occupied cells and totals.
Integer coefficients and the positive denominator of the compressed polynomial
are computed from the character and height. No floating-point data, stored
root lists, or adaptive boundary meshes are inputs to these calculations.
The report explains which ordinary analytic results give the replay meaning.

model32.py adapts ProveIt's translation addendum, part 9, boundary/critical_strip.py,
Git blob d6bbc2d7a7bc2d5b03a74492098ab52902aeeaf9 at c1fcbc2065fd.
It increases Euler--Maclaurin order to 22, the phase argument divisor to 512,
and the uniform height bounds from 16 to 32. Its license is included.

SturmSigns.lean imports IPRADerivations.Core.CommonLemmas from the pinned
ProveIt repository. In its configured Lean context, `lake env lean
/path/to/SturmSigns.lean` checks the six-variable object-level sign theorem.
It was replayed with Lean 4.32.0 (commit 8c9756b28d64). The main report and
the archive's combined replay instructions give the full context.

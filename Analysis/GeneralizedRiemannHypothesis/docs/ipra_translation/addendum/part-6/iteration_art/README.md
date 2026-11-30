# Quantifier-free induction on a primitive recursive transition

Run `python replay.py` with Lean 4.32.0 on PATH, or set LEAN to its executable.
The script verifies the five verbatim primary-source modules against their
Git blob IDs and compiles them in an empty directory. It then compiles
DiskIteration.lean and checks all six axiom-audit outputs. The script uses
only the Python standard library.

The argument order in the ternary transition is counter, state, original
seed. The state recursion is the original iPRA primitive-recursion symbol.
Acceptance is the negative of the equality b(x)=0. closedIteration is an
empty-context proof of a closed object implication whose hypotheses quantify
over all transitions of the chosen f. closedDiskIteration instances the
literal disk predicate. For the actual bounded refinement the generic theorem
should be used on states incorporating the input disk and the arithmetic
slack invariant. Compiling this specific transition and proving preservation
are separate obligations.

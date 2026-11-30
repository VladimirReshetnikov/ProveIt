# Scalar extensions on projective directions

The quadratic certificate program requires only Python 3. It writes the
19 checked output records stored in certificates.json.

    python3 ray_certificate.py

The projective scan uses SymPy (tested with 1.14.0). It checks strict caps
on all rational projective directions with arbitrary algebraic scalars in
the examples from the paper. Its output is projective_replay.txt.

    python3 projective_scan.py

QuadraticRay.lean constructs derivations in the ProveIt object calculus.
From the ProveIt Lake project root, build the two imports and run the file
using its absolute location.

    lake build IPRADerivations.Core.Gcd IPRADerivations.Core.Integers
    lake env lean /absolute/path/to/QuadraticRay.lean

Its five axiom reports are included in kernel-audit.txt. The four open
rules and the universal closure of the binary inequality were elaborated
with the project's Lean 4.32.0 toolchain. The quadratic-field computations
and the bounded projective searches run separately from these derivations.

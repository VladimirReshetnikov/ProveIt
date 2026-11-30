# Object proofs for the packet exponent

Run `python3 replay.py` in this directory with Lean 4.32.0 in PATH, or set
`LEAN` to its executable. The script needs only the compiler and Python's
standard library. It checks the source Git blob identities, rebuilds the
dependency closure in a fresh directory, and checks all 21 public axiom audits
listed in the replay. Source paths and the pinned commit are in `sources.json`.

The eight new modules are ExponentDescent, PacketIntersection, PacketEdges,
OneDegree, FrobeniusReduction, TraceLift, RHProduct and RectangularSums. Their conclusions are object derivations in
`Prf PRAAx`. The variable-modulus Frobenius and Bézout interfaces take object
premises. The unconditional endpoint for degree one covers all packet layers.
TraceLift converts one modular scalar equality to the exact count. RHProduct
checks the complete original degree-one product and a two-way equivalence
with the original closed RH sentence. RectangularSums checks finite sum interchange for every PR body. The modular power-sum field count
is proved in the accompanying report.

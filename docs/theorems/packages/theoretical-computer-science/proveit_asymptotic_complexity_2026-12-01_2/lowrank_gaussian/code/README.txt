EXACT IDENTITY VERIFICATION

Run:
    python3 verify_identities.py --output ../verification.json

The verification program uses only the Python standard library. It implements
arithmetic in Q[t]/(t^3), a reverse automatic-differentiation tape, and small
no-pivot determinant/inverse circuits. Every check uses exact rational numbers.

The scalar tests recover arbitrary rectangular matrix products from second
coefficients of derivatives of one determinant. The inverse tests recover
products from second coefficients of a full covariance inverse. Both include
base factors with very small nonzero singular values. Additional checks cover
Sylvester's determinant identity and the claimed exponent formulas.

This program checks the reductions on small instances. It is not a formal
proof, an implementation of the imported fast multiplication algorithms, or
an empirical confirmation of an asymptotic lower bound.

PLOT REPRODUCTION

The optional plot uses numpy and matplotlib:
    python3 plot_exponents.py

It writes a vector PDF, a PNG, and a CSV table of exact rational exponent
values to ../figures/. The plot displays formulas proved in the paper,
conditional on its explicitly stated rectangular-multiplication premise.

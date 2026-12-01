# Disk and inverse-polynomial certificates

These scripts use only the Python 3 standard library (3.10 or later). Run them
from this directory, because `mesh_witness.py` imports the other two modules.

```sh
python3 -B disk_certificate.py
python3 -B attachment_evaluator.py
python3 -B mesh_witness.py
```

The top-level `python3 -B verify.py` runs the same three scripts in this
directory, together with the report's other checks.

`bad_disk(n)` is the Boolean predicate proposed for the universal arithmetic
sentence in the report (section "The disk certificate"). `Disk`, `encode` and
`decode` expose its data. True means the finite certificate validates.
Interval computations use exact `Fraction` arithmetic. `inverse_residual_bound`
checks a supplied polynomial using certified function samples and global bounds.
`inverse_budget` computes the conditional Harnack and Taylor truncation bounds
from the report. `rational_quadrature(D)` enumerates at most 3^D Gaussian
rational circle nodes with positive rational weights that exactly integrate
each power through degree D. The tests exhaust degrees 0 through 5 and verify
the individual moment factors through order 64. The degree-budget routine does
not construct a proof of the analytic hypothesis, and it does not construct a
polynomial.

`mesh_witness.py` implements the finite approximate-zero step of the disk
chapter: it goes from an accepted disk to a rational point where the function is
small. Values are Gaussian-rational pairs. The caller supplies a sampler with
the contract that `sample(w, eta)` returns a Gaussian rational within `eta` of
`f(w)`. The caller also supplies a Lipschitz bound on the square, the leading
coefficient and order, and a valid dominance ratio on the circle.
`witness(...)` checks that the boundary winding of the actual samples equals the
certified order. It then subdivides the boundary triangles to a depth fixed by
the Lipschitz bound and finds an image triangle containing the origin by
rational hull tests. It returns that vertex with a certified bound on `|f|`.
The routine never chooses a path in an infinite tree. That step, by weak König's
lemma, belongs only to the paper proof that produces a coded zero. The tests
cover a degenerate hull, shifted simple and double zeros, and a constant
function, which must be rejected because its winding disagrees.

`attachment_evaluator.py` provides the Dirichlet point-evaluation and
derivative estimates. It comes from an earlier unpublished archive and is a
byte-identical copy of `grh_arithmetic_reduction/certificate.py` from
`GRH_PA_PRA_feasibility(1).zip`, SHA-256
`77834d58009a07e04998b63de5957abee4b72818fa92eb00c5f53c93be93ee94`.
The disk test, the natural-number encoding, the inverse-witness routine and the
quantitative degree budget in `disk_certificate.py` are new. So is the
approximate-zero witness in `mesh_witness.py`, which reuses the arithmetic of
both other modules.

Each natural code begins with a leading 1 sentinel in base 2, followed by
Elias gamma encodings of each field plus 1. The first field is the modulus q.
After it come q signed table entries and five rational fields: the center's
real and imaginary parts, the radius, and the leading coefficient's real and
imaginary parts. Then come the natural order, the panels per quadrant, the
positive truncation cutoff and the dyadic precision exponent. A signed z is
encoded as 2z if it is nonnegative and as −2z−1 otherwise. Each rational field
uses a signed numerator code and a positive denominator encoded as the
denominator minus 1. The degree and mesh inputs may be very large.

These routines are executable reference specifications. The tests include
analytic model examples and coarse evaluations. They do not prove a universal
arithmetic sentence, and no Dirichlet counterexample is asserted.

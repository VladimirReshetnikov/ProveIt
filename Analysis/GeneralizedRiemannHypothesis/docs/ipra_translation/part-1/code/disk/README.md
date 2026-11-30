# Disk and inverse-polynomial certificates

Python 3 standard library only. Run both checks from this directory.

```sh
python3 disk_certificate.py
python3 attachment_evaluator.py
```

`bad_disk(n)` is the Boolean predicate proposed for the universal arithmetic 
sentence in the report. `Disk`, `encode` and `decode` expose its data. True 
means the finite certificate validates. Interval computations use exact 
`Fraction` arithmetic. `inverse_residual_bound` checks a supplied polynomial 
using certified function samples and global bounds. `inverse_budget` computes 
the conditional Harnack and Taylor truncation bounds from the report.
`rational_quadrature(D)` enumerates at most 3^D Gaussian rational circle
nodes with positive rational weights that exactly integrate each power through
degree D. The tests exhaust degrees 0 through 5 and verify the individual
moment factors through order 64. The degree-budget routine does 
not construct a proof of the analytic hypothesis or a polynomial by itself.

The Dirichlet point-evaluation and derivative estimates are from the first
user-supplied research report. `attachment_evaluator.py` is a byte-identical
copy of `grh_arithmetic_reduction/certificate.py` from
`GRH_PA_PRA_feasibility(1).zip`. SHA-256
`77834d58009a07e04998b63de5957abee4b72818fa92eb00c5f53c93be93ee94`.
The disk test, natural-number encoding, inverse-witness routine and quantitative
degree budget in `disk_certificate.py` were added for this report.

Each natural code begins with a leading 1 sentinel in base 2, followed by
Elias gamma encodings of each field plus 1. The first field is the modulus
q, followed by q signed table entries, five rational fields (center real and
imaginary parts, radius, leading coefficient real and imaginary parts), then
the natural order, panels per quadrant, positive truncation cutoff, and dyadic
precision exponent. Encode signed z by 2z if nonnegative and −2z−1 otherwise.
Each rational field uses a signed numerator code and a positive denominator
encoded by denominator minus 1. The degree and mesh inputs may be very large.
These routines are executable reference specifications. The tests include
analytic model examples and coarse evaluations; they do not prove a universal
arithmetic sentence.

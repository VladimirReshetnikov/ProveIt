# Executable construction and finite checks

These files implement the arithmetic-circuit construction in the paper. They do
not contain, instantiate, or numerically verify a universal single-fold
Diophantine polynomial. The assumed source theorem proves existence of such a
polynomial while leaving some fixed arithmetic constants unspecified. The
undecidability theorem is a mathematical consequence of that existence theorem.

`activated_diophantine.py` accepts an explicit integer polynomial and generates
the activated circuit, its quadratic residuals, and exact values of

    H(z,r) = 2 (1 + sum z_i^2) sum q_j(z)^2 + (a + 2s)^2 + r^2.

The inputs a and x_i are dormant only at zero; the selector is constrained to
zero or one; all constant gates are activated by s. Every auxiliary gate variable
is part of the occupation tuple and is uniquely fixed when the residuals vanish.

## Run

Python 3.10 or newer is sufficient for construction and exact finite checks:

```sh
python run_checks.py
```

Optional symbolic degree checks and formula exports use SymPy (tested with
version 1.14.0):

```sh
python -m pip install sympy==1.14.0
python run_checks.py
```

The output directory `verification/` contains a report, explicit toy circuits,
expanded formulas, and exact low-energy multiplicities.

## Examples and scope

The two single-fold toy inputs are:

* `P(a,x)=x-a`: one nonnegative witness for every a.
* `P(a,x)=x^2-a`: one nonnegative witness exactly when a is a square.

Both sets of indices are decidable. Their Hamiltonians therefore illustrate the
construction but do not witness noncomputability. Tests verify activation,
canonical dormancy, signed-polynomial circuit evaluation, zero-locus agreement
in finite boxes, the coercive bound on every invalid assignment tested, degree
bounds, and the unique vacuum ground state and unique energy-one excitation.
The low-energy enumeration is complete for these two toy models because their
witnesses and gate values admit elementary explicit bounds. That cutoff is
deliberately not presented as a cutoff for an arbitrary single-fold polynomial.

The mathematical proof, not the finite tests, establishes the general statements.
In particular, no amount of finite testing verifies the universal halting-set
instance or establishes novelty.

## Use with another explicit polynomial

```python
from activated_diophantine import ActivatedCircuit

# Powers are in the order (a,x).  This input is P(a,x)=3*a*x^2-5*x+7.
c = ActivatedCircuit({(1,2):3,(0,1):-5,(0,0):7}, witnesses=1)
z = c.assignment(index=2,witness=[3],selector=1)
print(c.variables)
print(c.residuals(z))
print(c.energy(z,r=0))
```

The compiler makes no claim that this arbitrary example is single-fold. The
source polynomial's single-fold property is a separate mathematical hypothesis.

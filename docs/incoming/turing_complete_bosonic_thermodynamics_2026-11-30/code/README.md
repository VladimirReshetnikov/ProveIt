# Reproducible algebraic construction

These artifacts implement and check the finite algebraic part of the paper.
They require Python 3.10 or newer and SymPy 1.12 or newer; the recorded run used
Python 3.12.14 and SymPy 1.14.0.

## Run the checks

From this directory:

```sh
python3 verify_construction.py
```

The script writes `verification_results.json`. It checks exact symbolic
identities, unique extensions in a bounded example, selector zeros, degree
bounds, energy inequalities, and the rational constants used in the robust
thermal decision theorem. Failures raise an exception and prevent a PASS result.

The universal single-fold Diophantine theorem is an external mathematical input
to the paper. The archive does **not** supply an expanded universal polynomial,
and these finite checks do **not** verify that theorem, prove undecidability by
experimentation, or compute a noncomputable partition function.

## Compile a supplied integer polynomial

```sh
python3 diophantine_compiler.py examples/square_relation.json --output examples/square_compiled.json
python3 diophantine_compiler.py examples/signed_relation.json --output signed_compiled.json
```

The first command's output is included as a reproducible example. Inputs use
schema `integer-polynomial-v1`: a variable list, a parameter list, and a list of
integer coefficients with nonnegative exponent vectors. For example,
`square_relation.json` specifies `P(e,x)=x^2-e`; it has one witness when `e` is a
square and none otherwise. The signed example exercises positive and negative
terms; no single-fold claim is made for it. No input expression is executed.

The compiler splits `P=P_plus-P_minus` and evaluates each part by an acyclic
network of addition and multiplication gates. Each gate introduces its output
as a natural variable. Its equation is `a-u-v=0` or `a-u*v=0`; nonnegative integer
constants are permitted operands. Thus every original assignment determines
exactly one tuple of gate variables, and the final output equality holds exactly
when the original polynomial is zero. All residual equations have degree at
most two, independently of the source degree.

The API also accepts an already constructed SymPy polynomial:

```python
import sympy as sp
from diophantine_compiler import compile_polynomial, fixed_hamiltonian, decision_family

e, x = sp.symbols("e x", integer=True, nonnegative=True)
system = compile_polynomial(x**2-e, (e, x), parameters=(e,))
values = system.extend({"e": 4, "x": 2})
assert all(q == 0 for q in system.residual_values(values))
fixed = fixed_hamiltonian(system, label="e")
family = decision_family(system)
```

For an indexed relation `P(a,e,w)` with declared parameters `a,e`, use
`fixed_hamiltonian(system, label="e", external_parameters=("a",))`. The set
index `a` stays external and `e` becomes an occupation label; the mode count
does not change with `a`. The command-line equivalent is
`--external-parameter a`. The tests check this option on `x^2-a-e`.

`homogenize_quadratic(q,z,b)` constructs `b^2*q(z/b)` coefficient by coefficient,
so it never divides by zero or substitutes `b=0` into a rational expression.

## Two Hamiltonian constructions

For the **fixed Hamiltonian**, original variables (including the program
label `e`) and all gate variables become number-operator modes, except any
explicitly designated external parameters. One extra mode
`b` selects the vacuum or the original Diophantine relation. With `z` the old
variables and `R=1+len(z)`, the code constructs

```text
T = [b(b-1)]^2 + sum_i [(1-b)z_i]^2 + sum_j [q_j^h(b,z)]^2
H = e+b + 2R(1+b+sum_i z_i) T.
```

For the **decision family**, designated parameters stay external and the same
gate network is used for all parameter values. If `s` is the number of modes,
the code constructs

```text
D = 1-b + 2s(1+b+sum_i z_i) T.
```

The degree bounds count oscillator number variables, with external parameters
held fixed. `T` has degree at most four; both Hamiltonians have degree at most
five in number operators and word length at most ten after `N_i=a_i^dagger*a_i`.
Neither construction infers or checks an infinite single-fold promise. That
promise is a hypothesis supplied by the mathematical source.

The checks include a smaller hand-reduced three-mode example with
`q(e,x)=e-x^2`, whose homogenization is `b*e-x^2`. This gives an independent
example without compiler gate modes. Its selected excited energies are
`e+1` for squares `e=0,1,4,9,...`. It is a decidable illustration.

## Exact thermal and perturbation constants

The verification script uses rational arithmetic to establish the numerical
envelopes in the paper. At inverse temperature two, `u=exp(-2)<1/7`, and the
nonhalting decision-family trace is bounded above by

```text
u + u^3/(1-u) < 43/294 < 1/6.
```

For a bounded self-adjoint perturbation with operator norm at most `1/8`, the
paper's min-max argument shifts each eigenvalue by at most `1/8`. It gives a
remaining gap at least `3/4` and multiplies heat-trace bounds by at most
`exp(1/4)<4/3`. The exact rational check is

```text
(4/3)*(43/294) = 86/441 < 1/4,
exp(-1/4) > 3/4.
```

The perturbation result concerns the decision **family**. No claim is made that
an arbitrary perturbation preserves the exact Turing degree of the fixed
Hamiltonian's partition value.

## File roles

- `diophantine_compiler.py`: construction API and JSON command line.
- `verify_construction.py`: reproducible finite algebraic and rational checks.
- `verification_results.json`: the result of the recorded verification run.
- `examples/square_relation.json`: decidable single-fold toy input.
- `examples/signed_relation.json`: mixed-sign compiler input.
- `examples/square_compiled.json`: generated quadratics and Hamiltonians.

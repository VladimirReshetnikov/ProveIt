# Object proof interfaces

## Reproduce the native proof

Run `python3 verify_exponents.py` from this directory with Python 3.10 or later.
The generator reconstructs the proof, verifies that it matches the distributed JSON,
and replays the independent checker in a fresh process. A successor added to
the right side of the submitted equation and a deleted induction step are both rejected.
A direct replay uses `python3 raw_checker.py < prime_exponent_native.json`.

The proof has no hypotheses. Its four free number variables in order are
`p, a, b, s`. Write `I(n,t;u.h)` for iterating the operation indicated by
the body `h` on seed `t` through `n` steps. Define

    plus(x,y)    = I(y,x;u.S(u))
    times(p,x)   = I(x,0;v.plus(v,p))
    P(p,k,s)     = I(k,s;u.times(p,u))

The checked goal is

    P(p,plus(a,b),s) = P(p,b,P(p,a,s)).

This is the exponent sum law for seeded prime-power updates,
`s·p^(a+b) = (s·p^a)·p^b`, and holds for every natural p. The base
case simplifies the zero iteration on both sides. The induction step
unfolds a successor addition and both successor iterations, then transports
the induction hypothesis through `times(p,_)`. Free numerical variables
range arbitrarily. One can use this algebraic step to fold multiple divisor
contributions into one Euler-product exponent. The full counting identity,
the packet's particular compiled multiplication and power codes, and the
analytic estimates each require further derivations.

`raw_checker.py` is the unmodified upstream checker, from
[ProveIt at dfc7589a651a](https://github.com/VladimirReshetnikov/ProveIt/blob/dfc7589a651afabeec88510a55a1177516dd95e3/Logic/PrimitiveRecursiveArithmetic/ConciseIPRA/Artifacts/full_normalization/goal_checker/code/raw_checker.py).
Its Git blob is `54420de88335c456325f583e8522083798afb300` and its SHA-256 is
`6af3134ce7c917d54b77ce552038ac23bac359b2b77ef78b181ddde291848556`.
The upstream root license accompanies it. SHA-256 of the JSON including its
terminating LF is `824d6aacb96b830b22cdac76b43c28ec68ccd066e3fa573fbec5adda1fcf0750`.

The raw checker accepts certificates for a scalar presentation of iPRA.
A further term-correspondence proof would identify this iteration program
with the literal power symbol in the Riemann packet. The present replay
does not perform Lean elaboration or translation of the global GRH proof.

## Lean last-step adapter

`GRHEndpointAdapter.lean` specializes the existing repository theorem
`proof_translation` to the exact existing closed formula. The parameter
`h` has type `Prf CPRAAx [] RiemannIPRA.GRH`. This is the principal
classical-PRA input that the mathematical port must still construct.
The other declaration is the definitional equality `trN GRH = GRH`.
These declarations were checked against their source interfaces.
This environment had no matching Lean executable, so the adapter has not
been compiled here.

Use the pinned repository root, whose `lean-toolchain` specifies Lean
4.32.0. With the root Lake dependencies installed, run

    lake build +IPRADerivations.Foundations.NegativeTranslation +IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses
    lake env lean /absolute/path/to/GRHEndpointAdapter.lean

These commands check the conditional adapter. The `#print axioms` output
describes Lean metatheory dependencies. Object theory is determined
by the indexed `Prf PRAAx` conclusion and its empty context.

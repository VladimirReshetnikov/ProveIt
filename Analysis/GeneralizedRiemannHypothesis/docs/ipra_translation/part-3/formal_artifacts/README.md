## Replay

With Python 3.10 or later and Lean 4.32.0 on PATH, run these commands in this directory.

```sh
python3 -B replay.py
lean PinnedPacket.lean
```

The first command regenerates the raw scalar proof trees in memory and compares them to the submitted JSON. It runs the unmodified checker in separate processes on the original proof and three damaged packets per sequent. No Python package installation is needed. The JSON files can also be supplied directly to the checker on standard input. The scalar proofs require only numerical variables, hypotheses, iterator equations, transport and induction.

The second command independently elaborates the pinned packet programs and proves the implication from the four natural error inequalities to vanishing of the compiled excess. It uses Lean's bundled Std. The two numerical cutoffs are exactly n and 2n, with n=t+100, degree m=d+1, and level parameters 0,0,1. The proof checks the compiler evaluator and floor-log reading in the same file. Its hypotheses supply the mathematical input about the prime products. It is a statement about the standard natural-number interpretation and carries no internal iPRA sequent claiming GRH.

The namespace declarations, programs and semantics retained from ProveIt are pinned to dfb23ca4949d4f8768d5a2db872459e5a5c729ec. The file records seven literal ranges of upstream sources in source-ranges.json. Apart from these excerpts, PinnedPacket.lean supplies Std imports, numerical notation, a simp rule proved by reflexivity, namespace delimiters, and the new endpoint argument. No project-wide rebuild is required for this replay. Optionally run the following to compare all seven excerpts and parent blobs with an external checkout.

```sh
python3 check_source.py /path/to/pinned/ProveIt
```

The two replay logs contain the recorded results. The upstream license applies to the checker and copied Lean sources.

[ProveIt at the pinned revision](https://github.com/VladimirReshetnikov/ProveIt/tree/dfb23ca4949d4f8768d5a2db872459e5a5c729ec)

## Closed negative-translation adapter

Run `lean ClosedAdapter.lean` with Lean 4.32.0. This separately rebuilds the pinned scoped syntax, natural deduction, primitive-recursion axioms, and atom-preserving negative translation. To run with Std alone, the standalone file expresses short vectors by Fin.cases, proves the unit and two-element finite-case splits with omega, uses core conversion syntax, and supplies a direct derivation of equality decidability from the pinned monus laws. The latter first decides whether each of the two truncated differences is zero. If both are zero, the monus maximum law proves equality. A nonzero difference rules out equality by substitution and the self-monus law. The actual formula's hierarchy and PR programs are retained.

The final `GRHPort.classicalPRA_to_iPRA` theorem has exactly one hypothesis, an object derivation of the specified G in CPRAAx. Its conclusion is an object derivation of G in PRAAx. Both its axiom report and that of `matrix_unchanged` contain only propext and Quot.sound. Lean checks the proof bodies in this standalone build. Rebuilding the full external Lake project with Mathlib is a separate operation.

## Indexed object judgment for the dyadic bound

```sh
lean -o ClosedAdapter.olean ClosedAdapter.lean
LEAN_PATH=. lean ObjectEndpoint.lean
```

For arbitrary scoped terms and an arbitrary hypothesis context, GRHPort.object_endpoint combines four enclosures, a radius comparison, and the square-root comparison into a proof of the final truncated subtraction equaling zero in Prf PRAAx. Here the core terms represent addition, multiplication and monus. The next file proves the matching equation for the outer compiler applications in the same Prf judgment.

## Literal conclusion under both original binders

```sh
lean -o ClosedAdapter.olean ClosedAdapter.lean
LEAN_PATH=. lean -o ObjectEndpoint.olean ObjectEndpoint.lean
LEAN_PATH=. lean PacketEndpoint.lean
```

The unconditional object equality GRHPort.Compiler.readExcess derives the actual compiled excess in its (d,0,0,1,t) specialization as the core monus expression. It proves the projections, argument vectors, composition equations, arithmetic symbols, literal two-step exponentiation, numerical literals including 100, and both compiled cutoff evaluations symbolically in Prf. The symbol for the computed allowance and both logProduct values remain the literal source terms.

The theorem GRHPort.Compiler.packet_from_enclosures takes four numerical terms of scope two and six derivations in empty object context. Two universal introductions produce exactly Prf PRAAx [] RiemannIPRA.GRH. The file does not supply the analytic or arithmetic derivations of those six premises. Both printed axiom lists consist of propext and Quot.sound.

## Exact floor root and final two-premise theorem

Compile PacketEndpoint with `LEAN_PATH=. lean -o PacketEndpoint.olean PacketEndpoint.lean`, then run `LEAN_PATH=. lean OptionalRoot.lean`. The top-level replay driver handles these dependencies in a temporary directory. The two internal inequalities for the integer square root of the cutoff discharge its defining specification. With the lower log product as centre, zero as its radius and floor-root times the compiled allowance as the other radius, only two signed inequalities remain. The checked `GRHPort.Compiler.packet_from_signed_bounds` returns the original closed judgment once both are supplied. Both premises concern the literal open terms in scope two, in an empty hypothesis context.

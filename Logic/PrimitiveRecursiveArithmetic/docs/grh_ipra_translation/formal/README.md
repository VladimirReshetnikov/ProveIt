# Formal artifacts

This directory holds the proof objects described in the report's section
"Formal artifacts". `native/` contains raw scalar iPRA proofs checked by the
repository's unmodified checker. `lean/` contains a standalone Lean 4.32.0
reconstruction of the pinned endpoint, plus the Lake-project form of the adapter.
None of these files derives the closed judgment `Prf PRAAx [] RiemannIPRA.GRH`.
The checked endpoint theorem still needs two signed object-level premises, and
the adapter needs a classical PRA derivation `Prf CPRAAx [] G`.

The simplest replay is the top-level driver, run from any directory:

```sh
python3 -B verify.py            # native proofs and all exact checks (Python 3.10+)
python3 -B verify.py --lean     # also elaborates lean/ (Lean 4.32.0 on PATH)
python3 -B verify.py --lean --lean-bin /path/to/lean
```

Only the Python standard library and Lean's bundled `Std` are used. The recorded
outputs are in `../provenance/replay-logs/`.

## native/: scalar proofs

`raw_checker.py` is the unmodified upstream
[goal-directed raw checker](https://github.com/VladimirReshetnikov/ProveIt/blob/dfb23ca4949d4f8768d5a2db872459e5a5c729ec/Logic/PrimitiveRecursiveArithmetic/ConciseIPRA/Artifacts/full_normalization/goal_checker/code/raw_checker.py).
It is the same file at `dfc7589a651a` and `dfb23ca4949d`: Git blob
`54420de88335c456325f583e8522083798afb300`, SHA-256
`6af3134ce7c917d54b77ce552038ac23bac359b2b77ef78b181ddde291848556`. Its header
refers to `../FORMAT.md`. That file is the upstream
[format description](https://github.com/VladimirReshetnikov/ProveIt/blob/dfb23ca4949d4f8768d5a2db872459e5a5c729ec/Logic/PrimitiveRecursiveArithmetic/ConciseIPRA/Artifacts/full_normalization/goal_checker/FORMAT.md)
and is not copied here. The checker reads a JSON certificate on standard input.
It accepts exactly when it exits with status 0 and prints `ACCEPT`.

Each replay script checks the checker's digest and regenerates its proof from
the generator. It compares the result with the distributed JSON, then runs the
checker in a fresh process on the proof and on damaged controls. Run each one
from this directory:

```sh
cd native
python3 -B verify_exponents.py      # four-variable exponent identity
python3 -B replay_affine_blocks.py  # five-variable iteration identity
python3 -B replay_packet.py         # three packet sequents
```

| Certificate | Generator | Replay | Content | SHA-256 |
|---|---|---|---|---|
| `prime_exponent_native.json` (8246 bytes) | `make_prime_certificate.py` | `verify_exponents.py` | Variables `p,a,b,s`, no hypotheses: `P(p,plus(a,b),s) = P(p,b,P(p,a,s))`, i.e. `s·p^(a+b) = (s·p^a)·p^b` | `824d6aacb96b830b22cdac76b43c28ec68ccd066e3fa573fbec5adda1fcf0750` |
| `affine_blocks.json` (101608 bytes) | `build_blocks.py` | `replay_affine_blocks.py` | Variables `p,c,a,b,s`, no hypotheses: `U(a·b,s) = iterate(b,s, x => U(a,x))` for `U` iterating `x ↦ px+c` | `0752812fe6240397da1150e5d9fea84c5510d29428f60458bebbab66bde394a7` |
| `dyadic_upper.json` | `build_packet.py` | `replay_packet.py` | From `a+s=2M+e` and `M+t'=b+f` derive `a+(s+2t')=2b+(2f+e)` | `bedeffa85f05c7c906bf92f04db4d185540a0b5fe0bb0a8dcc74f64afa5718a8` |
| `dyadic_lower.json` | `build_packet.py` | `replay_packet.py` | From `2M+s=a+e` and `b+t'=M+f` derive `2b+(2t'+s)=a+(2f+e)` | `eb0b5e3deabb329bbd7f9e022f651179c55bb8891c3598c154b36a2020c2374a` |
| `square_budget.json` | `build_packet.py` | `replay_packet.py` | From `D+u=hA` and `h²+v=n` derive `D²+[(Du+u(D+u))+vA²]=nA²` | `3527c7c479d4bbd5807b677f30ff306ef5cf39c2b0161839ec8705499ff71e5c` |

Here `plus(x,y)` iterates successor on `x` for `y` steps,
`times(p,x)` iterates `v ↦ plus(v,p)` on `0` for `x` steps, and
`P(p,k,s)` iterates `u ↦ times(p,u)` on `s` for `k` steps.

These are the rejection controls:
- exponent identity: a successor added to the right side; the induction step deleted;
- affine blocks: one extra update in each block (`a` to `a+1` on the right); all inner inductions erased;
- each packet sequent: either hypothesis deleted; the right side of the conclusion incremented (nine tests in all).

You can also run the checker on a certificate directly, without the generator:

```sh
python3 raw_checker.py < affine_blocks.json
```

The generators use named syntax only to produce well-scoped de Bruijn terms,
and that syntax is not trusted. The checker alone decides acceptance. The
certificates do not identify their iteration programs with the packet's
compiled multiplication and power codes. They also do not produce the actual
prime exponents or any analytic estimate.

## lean/: standalone reconstruction

The files need Lean 4.32.0 and its bundled `Std` only. No Lake project or Mathlib
is involved. `verify.py --lean` compiles them in this order, writing the
intermediate `.olean` files to a temporary directory on `LEAN_PATH`. The
equivalent manual commands are:

```sh
cd lean
lean PinnedPacket.lean
mkdir -p build
lean -o build/ClosedAdapter.olean ClosedAdapter.lean
LEAN_PATH=$PWD/build lean -o build/ObjectEndpoint.olean ObjectEndpoint.lean
LEAN_PATH=$PWD/build lean -o build/PacketEndpoint.olean PacketEndpoint.lean
LEAN_PATH=$PWD/build lean OptionalRoot.lean
rm -r build
```

`PinnedPacket.lean` stands alone. The other four form an import chain,
`ClosedAdapter` ← `ObjectEndpoint` ← `PacketEndpoint` ← `OptionalRoot`.

| File | Main declarations | Checked content | Axiom report |
|---|---|---|---|
| `PinnedPacket.lean` | `PinnedPacket.excess_eq`, `PinnedPacket.localized_excess_zero`, `DyadicEndpoint.packet_budget` | Standard-model value of the compiled `excess` at `(d,0,0,1,t)`. Four integer enclosures of the two binary logs force it to zero. | `propext`, `Classical.choice`, `Quot.sound` |
| `ClosedAdapter.lean` | `GRHPort.matrix_unchanged`, `GRHPort.classicalPRA_to_iPRA` | `trN G = G`. `Prf CPRAAx [] G → Prf PRAAx [] G`, with exactly one premise. | `propext`, `Quot.sound` |
| `ObjectEndpoint.lean` | `GRHPort.object_endpoint` | In any context, six inequalities between arbitrary terms derive `D² ∸ nA² = 0` in `Prf PRAAx` | `propext`, `Quot.sound` |
| `PacketEndpoint.lean` | `GRHPort.Compiler.readExcess`, `GRHPort.Compiler.packet_from_enclosures` | Unconditional object reading of the compiled excess. The closed judgment follows from six empty-context premises. | `propext`, `Quot.sound` |
| `OptionalRoot.lean` | `LeanProofs.IPRA.isqrt_le`, `LeanProofs.IPRA.lt_isqrt_succ_sq`, `GRHPort.Compiler.packet_from_signed_bounds` | Internal floor square root. The closed judgment follows from exactly two signed premises, `a ≤ (b+b)+hA` and `b+b ≤ a+hA`, about the literal compiled terms. | `propext`, `Quot.sound` |

The axiom reports describe the Lean metatheory. The object theory is given by
the indexed conclusion `Prf PRAAx` (or `Prf CPRAAx`) and its context.

`PinnedPacket.lean` keeps the pinned namespaces and the literal source text of
seven upstream files: the PR constructors, packet programs, evaluator,
compiler-correctness proof and binary-log semantics. It adds `Std` imports, one
numerical notation, a simplification lemma proved by reflexivity, namespace
delimiters and the new endpoint argument. `source-ranges.json` records each
excerpt's upstream path, Git blob, source and local line intervals, and SHA-256.
You can compare all seven against an external checkout of
`dfb23ca4949d4f8768d5a2db872459e5a5c729ec`:

```sh
python3 -B check_source.py /path/to/ProveIt
```

`ClosedAdapter.lean` rebuilds the pinned scoped syntax, natural deduction, the
primitive-recursion axioms, the atom-preserving negative translation and the
literal formula `RiemannIPRA.GRH`. To build with `Std` alone, it writes short
vectors with `Fin.cases` and proves the unit and two-element case splits with
`omega`. It also derives atomic decidability directly from the pinned monus laws.

## In the Derivations library

The endpoint is now part of the Lake library under
[`Logic/PrimitiveRecursiveArithmetic/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH`](../../../../../Logic/PrimitiveRecursiveArithmetic/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/).
It is checked against the library itself, not against the standalone reconstruction above.
`ExcessReading.readExcess` is the reading of the compiled excess. `SignedEndpoint.grh_of_signed_bounds`
is `packet_from_signed_bounds`. `SignedEndpoint.grh_of_classical` is the adapter of
`GRHEndpointAdapter.lean`. `grh_of_classical_signed_bounds` also accepts classical-PRA derivations
of the two signed premises. The order lemmas and the floor square root come from the library's
`Core` modules. Later modules of the same area go further. They read the whole compiled prime
product inside iPRA and settle every cutoff `n ≤ 250000·(m+1)⁶` by the elementary product bound.
They also carry the binary floors through, and reduce the exponent bound to the finite-field
count for `X^m − 1` over `F_p`. The open premises are then that count and two floor-free bounds on
the ratio `A_m(2n)/A_m(n)²` for larger `n`. The formalization ledger is
[`GRH-CLAIMS.md`](../../../../../Logic/PrimitiveRecursiveArithmetic/Derivations/GRH-CLAIMS.md).
The files in `lean/` stay as the report's replay record.

## lean/GRHEndpointAdapter.lean: Lake-project form, not compiled here

This file states the same two declarations as `ClosedAdapter.lean`. Here they
are written against the repository's own modules
`IPRADerivations.Foundations.NegativeTranslation` and
`IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses`, pinned to
`dfb23ca4949d4f8768d5a2db872459e5a5c729ec`. The file was checked against those
source interfaces but has not been compiled here. To check it, start from the
pinned repository root (its `lean-toolchain` specifies Lean 4.32.0) with the root
Lake dependencies installed, and run:

```sh
lake build +IPRADerivations.Foundations.NegativeTranslation +IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses
lake env lean /absolute/path/to/formal/lean/GRHEndpointAdapter.lean
```

Building the full Lake project with Mathlib is separate from the standalone
replay above.

## License

`UPSTREAM-LICENSE.txt` is the ProveIt root license (MIT No Attribution). It
covers `native/raw_checker.py` and the Lean source text copied from ProveIt into
`lean/`: the seven excerpts in `PinnedPacket.lean`, the reconstructed
declarations in `ClosedAdapter.lean`, and `GRHEndpointAdapter.lean`.

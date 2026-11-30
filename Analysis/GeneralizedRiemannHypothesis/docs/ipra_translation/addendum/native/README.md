# Weighted interpolation slacks in scalar ConciseIPRA

Run `python3 -B replay_weighted.py` with Python 3.10 or later.
This replays two proofs for arbitrary natural inputs.

| Packet | Free variables in de Bruijn order | Premises | Conclusion |
|---|---|---|---|
| weighted_identity.json | r, s, a, b, u, v | Empty | r(a+u)+s(b+v)=(ra+sb)+(ru+sv) |
| weighted_slack.json | r, s, a, b, u, v, U, V | a+u=U and b+v=V | (ra+sb)+(ru+sv)=rU+sV |

The second packet transports two explicit nonnegative integer slack witnesses through a weighted sum. For a rational convex combination, clearing the denominators leaves this identity for its numerator. A caller must establish the two endpoint witnesses, the common denominator and its positivity, and the connection between the encoded naturals and the analytic data.

Both proofs use scalar successor iteration for addition and repeated addition for multiplication. They are certificates for the repository's scalar calculus. They do not identify those iteration programs with a separate Lake project's PR symbols.

The replay program rebuilds both proof trees, compares the serialized bytes to fixed SHA-256 values, independently builds the two raw sequent trees, and calls the unmodified repository checker in a fresh process. It rejects a successor inserted on the right and an erased proof for each packet. Deleting either hypothesis of the witness packet also rejects.

`raw_checker.py` is copied from ProveIt's `Logic/PrimitiveRecursiveArithmetic/ConciseIPRA/Artifacts/full_normalization/goal_checker/code/raw_checker.py`, Git blob `54420de88335c456325f583e8522083798afb300`. Its SHA-256 is `6af3134ce7c917d54b77ce552038ac23bac359b2b77ef78b181ddde291848556`. The proof generator reuses the upstream `Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/formal/native/build_packet.py` verbatim. The upstream license is included.

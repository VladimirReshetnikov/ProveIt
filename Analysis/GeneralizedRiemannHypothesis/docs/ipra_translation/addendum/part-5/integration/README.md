# Unmodified root-project adapter

In a checkout of ProveIt at the revision in `pins.json`, run the archive's
`python3 integration/replay.py /path/to/ProveIt`. Use the repository's Lean
4.32.0 toolchain. The optional `--lake /absolute/path/to/lake` selects a
particular Lake installation. The checkout must contain the recorded source
files and allow Lake to materialize or use its locked dependencies.

The script verifies the root project files and the transitive ProveIt input
blobs, builds the two original module targets under the root Lake configuration,
and checks all nine external Git revisions. It compiles the upstream
`GRHEndpointAdapter.lean` byte-for-byte, records the conditional theorem's
axiom audit, and checks that its output object file exists. The final check
takes the disk-cut proof bodies from the archive and replaces their standalone
import by the authoritative `IPRADerivations.Core.Order` in a temporary file.

The adapter is a conditional conversion of a classical PRA derivation into an
intuitionistic one. It requires a derivation of the project's literal GRH
sentence as its argument.

## Packet and disk proof families

Use `python3 integration/packet_replay.py /path/to/ProveIt` for a fresh
temporary build of the packet, geometric-filter and bounded-witness modules.
The same `--lake` option is supported. This script selects authentic
`IPRADerivations.Core.Pairing` and the authentic
`IPRADerivations.AnalyticNumberTheory.Riemann.ArithmeticReading` as additional
Lake targets. It runs Lean in the resulting project environment.

The compatibility module named `ClosedAdapter` imports the original receiver
and defines a single abbreviation for `Fin.cases`. In `ObjectEndpoint` the
reconstructed order library is replaced with the one already imported by the
receiver. In `OptionalRoot` the reconstructed square-root implementation is
replaced by `Core.Pairing`, retaining two supplementary substitution lemmas
and the entire packet theorem block. In `ArithmeticBase` the original
compiler semantics and arithmetic reading are imported and the supplement's
additional scalar symbols and their correctness proofs are retained.
The handful of formerly ambiguous tactic arguments are fully qualified:
the order lemma in `Descent` and the quotient in four simplifier lists.
All these edits are temporary, reproducible string operations shown in
`in_project`. The packet formulas, bounds, checker and hypotheses in the
new theorem statements are preserved.

`packet_replay.txt` records the checked source modules and host axiom audit
for each new theorem. A successful replay requires every expected theorem
and rejects unapproved host axioms or a proof placeholder.

## Original Fermat and Euclidean results

The additional source pins in `packet_pins.json` include the original `Core.EuclidLemma` and `AnalyticNumberTheory.Fermat` targets and their local source dependencies. The combined replay also compiles the three project-specific files in this directory.

* `ProjectBezout.lean` uses the original Euclidean and signed Bézout terms. Its `offOneAtPrime` derives the off-one value of the finite geometric sum directly from the packet's accepted prime, the indicated range, and the row's root equation.
* `StockFermat.lean` identifies the two power and remainder programs, proves that the literal prime mask supplies the library prime predicate, and imports its Frobenius equation. It also proves that the explicit Fermat inverse works throughout the nonzero residue range.
* `ProjectReduction.lean` proves `packetGcdAtPrime` with primality as its only premise. For positive degree it replaces the exponent of the first-layer root count by the gcd with the group order. `packetCoprimeAtPrime` evaluates that count to one when the gcd is one.

The source test and the gcd refer to the exact terms in the checked statements. The general divisor-degree count and the higher-layer budget remain the next arithmetic obligations.

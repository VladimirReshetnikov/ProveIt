REFERENCE IMPLEMENTATION: BOUNDED WITNESS RECOVERY

Run with Python 3.10 or later, using only the standard library:
    python3 test_reference_index.py

The test writes ../outputs/verification.json. It exhaustively checks every
pair of subsets of universes of sizes 1 through 6 for every allowed cap,
as well as universal-selector isolation, stale singleton queues, adaptive
queries, signed cancellation, rational weight updates, zeroing, tropical
products, and the distinction between current weight sparsity and envelope
sparsity.

This module does not implement the fast Anthropic matrix-entry oracle or
Indyk's asymptotically efficient selector construction. It substitutes direct
O(D)-time inner products and a universal selector built from binary-coordinate
patterns. These substitutions permit complete small-instance checks of the
new reduction without pretending to validate the upstream algorithms or the
asymptotic running time by experiment.

The selector construction is elementary: given a label and at most K-1
competitors, choose one binary coordinate on which it differs from each
competitor. The mask fixing the union of those coordinates to the target's
bits isolates the target. All such masks are included. This is intentionally
only a small-instance reference construction.

There is no dependency on external libraries or network access.

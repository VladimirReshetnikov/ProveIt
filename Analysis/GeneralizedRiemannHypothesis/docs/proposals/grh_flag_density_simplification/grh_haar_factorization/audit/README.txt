Source audit artifacts
======================

Snapshot: VladimirReshetnikov/ProveIt at
9728890ff07679e97537b5c8ff90a9c948f867b7.

Reproduce the machine-readable source inventory and interface audit with:

    python audit_sources.py --repo /path/to/ProveIt --out /tmp/grh-audit

The checkout must be at the pinned commit and contain the complete
Analysis/GeneralizedRiemannHypothesis subtree. The script uses only the
Python standard library and git, reads the checkout, and writes JSON/TSV
into the output directory. It does not compile or check Lean proofs.

source_snapshot.json
    Exact source-module and physical-line counts, key-file hashes,
    complete src module inventory, and the 13 live proposal inventories.

flag_density_symbol_uses.json
    Anchored Lean declaration scan, skipping nested comments and strings,
    with code-only lexical uses outside FlagDensities.lean. This is not an
    elaborated dependency graph; it does not prove semantic removability.

proposal_audit_notes.txt
    Substantive review of the 13 live packages and conservatively excluded
    historical mechanisms, with failed-shortcut and uncertainty notes.

nonduplication.txt / nonduplication.tsv
    Focused comparison for the quotient-determinant first stage and the
    optional broader Haar-product/fixed-Levi QR extension.

historical_exclusions_source.tsv / historical_exclusions_provenance.json
    Verbatim copy and provenance of the prior 46-folder exclusion census.
    This is secondary historical evidence: the current audit did not
    independently reread every retired report.

The source counts exclude mathlib/dependencies, build outputs, proposal
prototypes, and the Challenge.lean file outside src. The last file is
hashed separately as part of the proof-entry context. Text and code
comments are included in physical line counts. Generated JSON has no
clock timestamp or absolute path, so reruns at the same checkout compare
byte for byte.

# Replay artifacts, part 2

Proof objects, checks and provenance cited in the report ([`../../report.pdf`](../../report.pdf)) as `artifacts/part-2/...`. They were produced against ProveIt revision [`b668b4bd86d0`](https://github.com/VladimirReshetnikov/ProveIt/tree/b668b4bd86d087cd626d830b10af32cc8ad18b09); pinned links in the report for this material use the same revision. Paths in this directory are relative to it, so run the replays from here. `../../verify.py --artifacts` runs this bundle together with the others.

The report's text is the merged document in `../../chapters/`; the separate report that originally accompanied these files has been folded into it.

## Replay

Python 3.10+ with assertions enabled, using only its standard library:

    python3 -B verify.py

To replay the exact finite examples and rebuild the object proofs with Lean 4.32.0:

    python3 -B verify.py --lean

Place the lean executable on PATH or set the environment variable LEAN to its absolute path.
The Lean compiler and its standard library are the only additional requirements.
No mathlib download or project bootstrap is needed. The native runner uses a temporary
build directory and audits theorem dependencies. See native/README.md for the checked
conclusions, the inherited receiver, and the identity of the pinned inputs.

## Contents

| Path | Purpose |
| --- | --- |
| native/ | Checked arithmetic derivations, pinned comparison modules, upstream license, replay script and log |
| analytic/ | Landen elimination at discriminants −7 and −23 and midpoint transport over a finite field |
| checks/averaged_selector.py | Two exact formulas for prefix means and comparisons of maximizing prefixes |
| checks/ideal_cover.py | Integer solver, certificate check, simultaneous twist examples and incompatible-stage controls |
| checks/local_isometry.py | Dyadic marked-isometry correction and a small definite level calculation |
| spine/ | Exact arithmetic for completed minors, rational norm and rank/cost examples |
| provenance/obligations.tsv | All 21 predecessor obligations and their status in this report |
| provenance/sources.tsv, provenance/endpoint-upstream.json | Source paths, revision links, Git blob hashes and original endpoint manifest |
| provenance/replay.txt | Complete output of the clean archive replay |

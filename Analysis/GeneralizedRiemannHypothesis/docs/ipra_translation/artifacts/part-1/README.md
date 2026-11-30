# Replay artifacts, part 1

Proof objects, checks and provenance cited in the report ([`../../report.pdf`](../../report.pdf)) as `artifacts/part-1/...`. They were produced against ProveIt revision [`9a2085644041`](https://github.com/VladimirReshetnikov/ProveIt/tree/9a208564404180e10f8d4a953028673a18f0b547); pinned links in the report for this material use the same revision. Paths in this directory are relative to it, so run the replays from here. `../../verify.py --artifacts` runs this bundle together with the others.

The report's text is the merged document in `../../chapters/`; the separate report that originally accompanied these files has been folded into it.

## Reproduce the checks

From the directory containing this README, run:

```sh
python3 -B verify.py
```

Use Python 3.10 or later, with assertions enabled. The scripts require only the standard library. The runner rebuilds the native proof trees, compares them with the archived packets, checks their sequents and rejects six deliberately damaged controls. Normal output is recorded in `provenance/replay.txt`. It also runs the selector, packet, phase, local-budget, ray-class and correlation examples. These checks run offline.

## Sources and files

| Path | Contents |
|---|---|
| `code/` | Exact arithmetic examples and negative controls |
| `native/` | Native scalar proof certificates, generator, checker, upstream license and documentation |
| `provenance/endpoint-pin.json` | Upstream formula tree and defining source blob IDs |
| `provenance/upstream-obligations.tsv` | Starting ledger, reproduced byte for byte |
| `provenance/sources.tsv` | Paths, Git blob IDs and revision-specific links |
| `provenance/replay.txt` | Expected output from the supplied runner |

The starting translation is pinned to commit `9a208564404180e10f8d4a953028673a18f0b547`. Its endpoint manifest records the earlier source revision `dfb23ca4949d4f8768d5a2db872459e5a5c729ec`. The analytic Lean sources were inspected at the named revision. The original Lean projects were not rebuilt for this report.

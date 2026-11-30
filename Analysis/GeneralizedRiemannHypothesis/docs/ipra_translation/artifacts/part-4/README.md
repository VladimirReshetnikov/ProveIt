# Replay artifacts, part 4

Proof objects, checks and provenance cited in the report ([`../../report.pdf`](../../report.pdf)) as `artifacts/part-4/...`. They were produced against ProveIt revision [`b2958fc80bbc`](https://github.com/VladimirReshetnikov/ProveIt/tree/b2958fc80bbc0d9fb4f6095fc160895e4e5d467a); pinned links in the report for this material use the same revision. Paths in this directory are relative to it, so run the replays from here. `../../verify.py --artifacts` runs this bundle together with the others.

The report's text is the merged document in `../../chapters/`; the separate report that originally accompanied these files has been folded into it.

## Contents

| Path | Contents and verification status |
| --- | --- |
| `provenance/`, `upstream/`, `native/upstream/` | Immutable source links, Git blob identities, replay records, the imported code needed to run offline, and upstream license notices. |

## Replay

Python 3.10 or newer suffices for the exact finite checks. All Python programs use the standard library. Run from this directory without Python optimization.

```sh
python3 -B verify.py
```

With Lean **4.32.0** on PATH, the following command additionally rebuilds the Lean modules in fresh temporary directories, audits the declared theorems and evaluates the generated vectors. Allow several minutes. To choose a specific executable, set the environment variable `LEAN` to its full path.

```sh
python3 -B verify.py --lean
```

The runner verifies pinned inputs and the two compiler source excerpts, compares regenerated Lean source and vectors byte for byte, and exercises the original rational reference using exact arithmetic. The Lean proofs of derivability construct inhabitants of the explicit object proof type. The printed Lean axioms apply to these host metatheorems. The two abstract mirror lemmas use no Lean axioms. The finite sample results are regression checks.

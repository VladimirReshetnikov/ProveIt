# Replay artifacts, part 7

Proof objects, checks and provenance cited in the report ([`../../report.pdf`](../../report.pdf)) as `artifacts/part-7/...`. They were produced against ProveIt revision [`40245fbaea8b`](https://github.com/VladimirReshetnikov/ProveIt/tree/40245fbaea8b8d2a9c4dc1519ce6cbfabdc1a5b1); pinned links in the report for this material use the same revision. Paths in this directory are relative to it, so run the replays from here. `../../verify.py --artifacts` runs this bundle together with the others.

The report's text is the merged document in `../../chapters/`; the separate report that originally accompanied these files has been folded into it.

## Contents and evidence

| Location | What to look for |
| --- | --- |
| `arithmetic/` | Four Lean modules, sixteen audited declarations and a bounded two-row cancellation algorithm. The proof for the full scan is on paper. |
| `provenance/` | Source blob IDs, source verification, numerical replay record and upstream license. |

The eight Lean modules contain 29 audited declarations. A declaration can be a rule over arbitrary terms and contexts or an explicitly closed object sequent. The logs give the host dependencies printed by Lean for the proof constructors. The general analytic and height theorems have mathematical proofs in the report. The finite example programs independently test their specified inputs.

## Reproduce the finite checks

Use Python 3.10 or later with assertions enabled. The projective test uses SymPy (tested with 1.14.0). From the extracted package root run

```sh
python3 -B verify.py
```

The command runs the polynomial scans, real-character checks, involution-class checks and projective examples. It also regenerates both Euler coefficient tables, the Euler Lean module and all 28 disk certificates in a temporary directory and checks the packaged copies. The disk verifier tests two corruptions of every stored record. Each finite calculation can also be run independently. The successful aggregate output is in `provenance/verification.txt`.

## Reproduce the object derivations

Use a ProveIt checkout at the commit above with its root Lake manifest, configured package dependencies and Lean 4.32.0. From the extracted package root, replace the first path with the absolute path to that checkout.

```sh
repo=/absolute/path/to/ProveIt
kit=$(pwd)
python3 provenance/check_sources.py "$repo"
python3 arithmetic/replay.py "$repo"
python3 euler/replay.py "$repo"
(
    cd "$repo" || exit 1
    lake build IPRADerivations.Core.CommonLemmas:olean IPRADerivations.Core.BoundedSums:olean IPRADerivations.Core.Gcd:olean IPRADerivations.Core.Integers:olean &&
    lake env lean "$kit/smoothing/QuadraticSmoothing.lean" &&
    lake env lean "$kit/smoothing/SignedAbel.lean" &&
    lake env lean "$kit/ray_art/QuadraticRay.lean"
)
```

The polynomial replay checks its source and dependency pins and builds a 40-module supplemental import graph. Both replay drivers accept `--lake /path/to/lake`. The remaining three standalone files import only the named repository modules. The build logs are in the corresponding section directories. The analytic Lean project has its own toolchain. Its full build was outside the verification recorded here.

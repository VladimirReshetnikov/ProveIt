# Replay artifacts, part 9

Proof objects, checks and provenance cited in the report ([`../../report.pdf`](../../report.pdf)) as `artifacts/part-9/...`. They were produced against ProveIt revision [`e34eaa298ffa`](https://github.com/VladimirReshetnikov/ProveIt/tree/e34eaa298ffae084be3878b092d17914a13c464f); pinned links in the report for this material use the same revision. Paths in this directory are relative to it, so run the replays from here. `../../verify.py --artifacts` runs this bundle together with the others.

The report's text is the merged document in `../../chapters/`; the separate report that originally accompanied these files has been folded into it.

## Reproduce the checks

Use Python 3.10 or later with SymPy installed. Run:

~~~sh
python3 -B verify.py
~~~

The program regenerates the complex-character certificate from exact rational arithmetic and checks equality with the supplied JSON. It then runs the residual factor, normalized jet, labelled exterior, finite-field chart, and height calculations. Python optimization must be disabled because the finite replays use assertions. The output is included in provenance/finite-replay.txt.

For the proof terms use a clean ProveIt checkout at the pinned revision. Initialize the root project's dependencies according to its Lake manifest, including the matching mathlib sources. The root arithmetic project uses Lean 4.32.0. From this folder run:

~~~sh
python3 provenance/check_sources.py /absolute/path/to/ProveIt
python3 -B verify_lean.py /absolute/path/to/ProveIt
~~~

An explicit Lake executable may be passed with the option --lake /path/to/lake. The verifier checks the commit and Lake dependency revisions, builds the arithmetic imports, applies the repository's own part-5 import adapter to the earlier supplemental files, and compiles the new files unchanged in a fresh temporary directory. At the pinned revision part 7 is under artifacts/part-7 and part 8 is under addendum/part-8; the verifier resolves its imports there. It checks the printed host axiom dependencies against propext, Classical.choice and Quot.sound. Object results are proofs under PRAAx. The list of host axioms alone does not determine their object statements. See provenance/lean-replay.txt for all accepted declarations. The analytic Lean project uses a separate Lean 4.35.0 toolchain and was reviewed at source level.

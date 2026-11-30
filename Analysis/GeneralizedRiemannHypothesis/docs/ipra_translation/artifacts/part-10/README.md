# Replay artifacts, part 10

Proof objects, checks and provenance cited in the report ([`../../report.pdf`](../../report.pdf)) as `artifacts/part-10/...`. They were produced against ProveIt revision [`2d326cea3c0e`](https://github.com/VladimirReshetnikov/ProveIt/tree/2d326cea3c0e8a023c41e25b119ba6a80709e55d); pinned links in the report for this material use the same revision. Paths in this directory are relative to it, so run the replays from here. `../../verify.py --artifacts` runs this bundle together with the others.

The report's text is the merged document in `../../chapters/`; the separate report that originally accompanied these files has been folded into it.

## Reproduce the finite computations

Use Python 3.10 or later with assertions enabled. The six calculations here use the standard library.

~~~sh
python3 -B verify.py
~~~

The boundary check regenerates the Euler–Maclaurin models and all segment subdivisions and compares their windings, margins and edge counts with the saved JSON. In each row, cells are ordered by the nonnegative height interval. Each pair comprises the central rectangle and the right rectangle. Its three integer entries are the winding, number of edges, and a lower bound on the boundary modulus multiplied by 65,536 and rounded down. Negative heights follow by conjugating the character.

## Reproduce the object proofs

Use a clean ProveIt checkout at the commit linked above with the root project's pinned Lake dependencies and Lean 4.32.0. From this directory run

~~~sh
python3 -B verify_lean.py /absolute/path/to/ProveIt
~~~

Use the optional argument --lake to name an explicit matching Lake executable. The script checks the root commit and dependency revisions, builds the root arithmetic prerequisites, applies the repository's own supplemental import adapter, and recompiles the supplemental and new modules in a fresh directory. The final replay covers seven delivered modules, 30 advertised declarations and 44 supplemental imports. The transcript identifies every audited declaration. Its host axiom inventory is restricted to propext, Classical.choice and Quot.sound. The result type of each declaration determines the claim established inside the object calculus. Root project artifacts may be cached; all listed supplemental imports and new modules are compiled afresh. The analytic Lean 4.35.0 project was inspected at source level.

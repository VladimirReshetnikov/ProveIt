# Dirichlet GRH in intuitionistic primitive recursive arithmetic

Open **report.pdf**. The report studies how to translate the ProveIt proof of
Dirichlet GRH into the closed object judgment

    Prf PRAAx [] RiemannIPRA.GRH

of intuitionistic primitive recursive arithmetic (iPRA). It gives a quantitative
bridge to the literal integer sentence, analytic inputs with explicit bounds,
the arithmetic of the scale fields and level primes, an algebraic computation of
the normalized CM theta jets, finite reductions of the theta-lift estimates, and
a Lean-checked endpoint that derives the closed judgment from exactly two signed
inequalities. The uniform common determinant estimate for one chain of lifts,
proved in a PRA-conservative calculus, remains open, so the closed judgment is
not proved here. Section 9 states that estimate and the status of all 21
obligations; `provenance/obligations.tsv` has the same ledger in tabular form.

All mathematical source links are pinned to ProveIt revision
`dfb23ca4949d4f8768d5a2db872459e5a5c729ec`. No change to the repository is
needed to read the report or replay the checks.

## Reading the report

| Section | Content |
|---|---|
| 1 | The target judgment, the literal integer sentence (G), the conservative intermediary and the negative-translation adapter |
| 2 | From prime-power estimates to (G): character counting, the one-sided contour theorem, binary floors |
| 3 | Analytic inputs: the bound at 1, the auxiliary twist, positive continuation, the signed window |
| 4 | The disk certificate, an optional alternative endpoint |
| 5 | Scales, fields and level primes |
| 6 | Normalized CM theta jets: the uniform bound, the algebraic reconstruction, good-prime denominators |
| 7 | The theta-lift estimates: projection cost, translates, minor selection, common height multiplier |
| 8 | Formal artifacts: native scalar proofs and the Lean endpoint |
| 9 | The outstanding estimate, completion criteria and the obligation ledger |

## Files

| Path | Content |
|---|---|
| `report.tex`, `chapters/` | TeX source of the report (`chapters/front.tex` is the opening summary) |
| `verify.py` | One entry point for every replay |
| `code/endpoint/` | Exact checks for the endpoint bridge, the finite rectangles and the contour budget |
| `code/analytic/` | Margin at one, auxiliary-prime size, signed window, level-prime windows |
| `code/disk/` | Disk evaluator and certificates (see its README) |
| `code/arithmetic/` | Norm construction, trace dual, the discriminant −7 CM fixture, residue exhaustion |
| `code/theta/` | Projection cost, translate trace, twist and Selmer precision, local combinations |
| `formal/native/` | Three scalar proofs in the repository's native format with the unmodified checker |
| `formal/lean/` | The Lean endpoint, the standalone adapter and the Lake-project adapter |
| `formal/README.md` | Replay instructions and provenance of the formal files |
| `provenance/` | Obligation ledger, source map, source pins, the pinned endpoint formula and replay logs |

## Replay

With Python 3.10 or later, from this directory:

    python3 -B verify.py
    python3 -B verify.py --lean

The first command uses only the standard library. It replays the five native
scalar certificates against the unmodified checker, together with damaged negative controls,
and runs every exact check. The second additionally elaborates the Lean files
with Lean 4.32.0 on PATH (`--lean-bin /path/to/lean` for another location); the
Lean files use only the bundled standard library. The latest output is in
`provenance/replay-logs/current-suite.txt`.

## Building the report

With TeX Live (Latin Modern, AMS, mathtools, microtype, geometry, booktabs,
tabularx, enumitem, xcolor, fancyhdr, titlesec and hyperref):

    latexmk -pdf report.tex

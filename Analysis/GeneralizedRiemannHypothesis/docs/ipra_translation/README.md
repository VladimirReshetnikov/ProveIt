# Dirichlet GRH in intuitionistic primitive recursive arithmetic

Open **report.pdf**. The report studies how to translate the ProveIt proof of
Dirichlet GRH into the closed object judgment

    Prf PRAAx [] RiemannIPRA.GRH

of intuitionistic primitive recursive arithmetic (iPRA). It gives:

- a quantitative bridge to the literal integer sentence;
- analytic inputs with explicit bounds;
- the arithmetic of the scale fields, the level primes and the definite unitary
  classes;
- an algebraic computation of the normalized CM theta jets;
- finite reductions of the theta-lift and determinant estimates and of the
  Selmer descent;
- the disk certificate with both disk–packet implications;
- Lean-checked object derivations at the literal endpoint, among them the
  first-layer exponent `gcd(m, p − 1)` at every accepted prime.

The uniform common determinant estimate for one chain of lifts, in a
PRA-conservative calculus, remains open, so the closed judgment is not proved.
Section 10 states that estimate and gives the status of all 21 obligations.
`provenance/obligations.tsv` has the same ledger in tabular form.

The report was assembled from a base report and seven later continuation reports,
merged by topic into one text. The base report's source links are pinned to
ProveIt revision `dfb23ca4949d4f8768d5a2db872459e5a5c729ec`. Material from the
later reports keeps the revision it was written against, through the pins
`\pinA`–`\pinG` in `report.tex`. No change to the repository is needed to read
the report or replay the checks.

## Reading the report

| Section | Content |
|---|---|
| 1 | The target judgment, the literal integer sentence (G), the finite-field reading of the exponent, the two descents, the conservative intermediary and the negative-translation adapter |
| 2 | From prime-power estimates to (G): character counting, the one-sided contour theorem, near scales, binary floors, the shorter finite transfer to the literal packet, split primes |
| 3 | Analytic inputs: the bound at 1, the auxiliary twist, positive continuation (pointwise and signed-average forms), the finite horizon of one box, the signed window |
| 4 | The disk certificate: evaluator, compiled predicate, both disk–packet implications in the object calculus, explicit witness terms, nested certificates for a coded zero |
| 5 | Scales, fields and level primes; the definite unitary classes and their local frames |
| 6 | Normalized CM theta jets: the uniform bound, reconstruction, coherent phases, the finite CM curve and its translates, the CM period unit, critical-pair labels, good-prime denominators, exact fixtures |
| 7 | The theta-lift estimates: projection cost, translates and rank, the Poincaré correlations and the coefficient evaluator, heights and the common multiplier, the completed and short-span determinant with its exact finite test |
| 8 | Selmer descent and twist precision: auxiliary primes, finitely many new primes per step, one twist per coefficient place, the twisted length test, exact local relations |
| 9 | Formal artifacts: native scalar proofs, the Lean endpoint and adapter, object derivations for division, the first-power scan, the first-layer exponent at every prime, the higher-layer budget, the degree-one specialization |
| 10 | The outstanding estimate, completion criteria, milestones and the obligation ledger |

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
| `artifacts/part-1/` … `artifacts/part-7/` | Proof objects, checks and provenance of the later material, one bundle per continuation report, each with its own `README.md` and `verify.py` and pinned to its own revision. The report cites them as `artifacts/part-N/...` |
| `provenance/` | Obligation ledger, source map, source pins, the pinned endpoint formula and replay logs |
| `provenance/merge/` | One table per chapter recording, for every section of the continuation reports, whether it was merged (and where), or omitted as a duplicate or as superseded |

## Replay

With Python 3.10 or later, from this directory:

    python3 -B verify.py
    python3 -B verify.py --lean
    python3 -B verify.py --artifacts
    python3 -B verify.py --artifacts --lean

The first command uses only the standard library. It replays the native scalar
certificates against the unmodified checker, together with damaged negative
controls, and runs every exact check of `code/`.

The second additionally elaborates the Lean files of `formal/lean` with
Lean 4.32.0 on PATH (`--lean-bin /path/to/lean` for another location). Those
files use only the bundled standard library. The latest output is in
`provenance/replay-logs/current-suite.txt`.

`--artifacts` also runs the seven bundle runners under `artifacts/`, one after
another. Their default checks use only Python. With `--lean` they also rebuild
their Lean modules, one at a time. Some bundles have further options, such as
replays against a root-project checkout; their READMEs describe them.

## Building the report

With TeX Live or MiKTeX (Latin Modern, AMS, mathtools, microtype, geometry,
booktabs, tabularx, longtable, enumitem, xcolor, fancyhdr, titlesec and
hyperref):

    latexmk -pdf report.tex

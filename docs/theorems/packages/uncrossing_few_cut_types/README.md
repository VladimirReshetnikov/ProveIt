# Uncrossing wires with few cut types

Simultaneous pieces, a semidefinite bound and Hadamard families — research note, 1 December 2026.

Develops the crossing decomposition of OpenAI's *Euclidean geometry in the asymptotic
spectrum of tensors* in the direction of **restricted families of cut types**
(equivalently: which partial transposes are needed to write the identity of
`(F^d)^{⊗k}` as a sum of operators of small partial-transpose rank).

## Results

All statements are conditional on two imported theorems (see `IMPORTED_INPUTS.md`) and hold over every field.

| | Statement | Where |
|---|---|---|
| 1 | **Hadamard families.** For `k = 2^m` wires with arbitrary rates `t`, the `k` Sylvester–Hadamard cut types (out of `2^(k-1)`) already attain the unrestricted optimum `‖t‖₂`. For general `k`, fewer than `2k` types suffice. For equal rates no family of fewer than `k` types attains it; `m` types always cost at least `‖t‖₁/√m`. | Thm 1.2 |
| 2 | **Criterion.** The semidefinite lower bound `Φ` equals the unrestricted optimum exactly for families carrying a weighted orthogonal array of strength two (at least `k` types; exactly `k` only for Hadamard matrices). `Φ = k²/m` for `m` pairwise orthogonal types; `Φ` is additive under the star composition of families. | Thm 1.3 |
| 3 | **Four equal wires.** With `m` cut types the best exponent is `4/√min(m,4)`. Of the 15 symmetry classes of families of cut types, the exponent is determined in 14 (`4, √10, 2√2, 1+√3, 4/√3, √6, √(4+2√2), 2, √(3+√5), 2, √5, 2, 2, 2`); the remaining class lies in `[2.3028, 2.3094]`. | Thm 1.4, Table 1 |
| 4 | **Planar cuts.** For the `k` planar cut types of `k` equal concurrent wires, `Φ = 1/sin²(π/2k)`; the exponent equals `1/sin(π/2k)` for `k ≤ 4` and lies in `[2/π, 0.6533]·k` for `4 | k`. | Thm 1.5 |
| 5 | **Limit of the method.** No placement of terminals and centres makes the two-centre price argument give more than `Φ`. | Prop 5.2 |

Operator form of (1) for four factors: the identity of `(F^d)^{⊗4}` is a sum of four operators whose partial
transposes on `∅, {2,4}, {3,4}, {2,3}` have rank `d^(2+o(1))`; no three transpose types achieve this
(three give at best `d^(4/√3)`), whereas for three factors all four types are needed (prior work).

The new construction tool is the use of *simultaneous pieces* (tensors that are small across two cuts at
once) for more than two wires: the cut of a piece is chosen only after seeing the pieces it is combined
with. In six of the 15 four-wire classes this beats every decomposition built from two-term crossings.

## What is prior work

- The unrestricted exponent `‖t‖₂` (`d^√k`): S. Sra, Hexagon 2611.01066; two wires: OpenAI.
- The vector obstruction (Theorem 5.1 here, reproved for completeness): X. Peng, Hexagon 2611.01470, and the
  ProveIt package `partial_transpose_rank`.
- Three wires with a missing type (exponent 2), rates `(u,u,v)`, and the two-wire trade-off region:
  ProveIt package `partial_transpose_rank`.
- Simultaneous pieces for two wires: Anthropic (ETH paper, App. B) and the ProveIt package
  `simultaneous_crossing_law_2026-11-30`.

The statements in the table above were not found in these sources or in `docs/theorems/RESULTS.md`
(searched 1 December 2026). This is a comparison with those sources, not a priority claim.

## Files

| File | Content |
|---|---|
| `paper/paper.pdf`, `paper/paper.tex` | The note (12 pages) with complete proofs relative to the two inputs |
| `paper/fig_atlas.png`, `paper/fig_planar.png` | Figures |
| `IMPORTED_INPUTS.md` | The two imported statements, their sources, and how they are used |
| `verification/uncross.py` | Reference implementation: patterns, SDP bound with projected primal/dual points, search over fusion schemes with independent replay, numerical game solver for strategies with simultaneous pieces |
| `verification/verify_exact.py` → `exact_report.txt` | 35 symbolic / high-precision checks |
| `verification/verify_numeric.py` → `numeric_report.txt`, `bounds_table.csv`, `four_wire_atlas.csv` | 41 numerical checks, the table of bounds, the four-wire atlas |
| `verification/make_figures.py` | Draws the figures from the CSV files |

## Reproduce

```sh
pip install numpy scipy sympy mpmath cvxpy matplotlib
cd verification
python3 verify_exact.py      # ~2 s
python3 verify_numeric.py    # ~40 s
python3 make_figures.py
cd ../paper && latexmk -pdf paper.tex
```

## Status and limits

- Conditional on the two imported statements; neither is tested by the scripts.
- The proofs do not depend on the computations, with one exception that is flagged in the paper:
  the lower end `(1+√13)/2` of the interval for the open four-wire class is the numerically
  computed value of the semidefinite program.
- The numerical game solver takes the supremum over the adversarial parameters on a refined grid, so its
  output is a lower estimate of the value of the best strategy. It was used to find strategies; the three
  strategies used in the paper are analysed by hand.
- Not solved: whether `υ² = Φ` for every family (smallest open cases: the four-wire class 7 and three
  wires with pairwise different rates and one type missing); the `m`-type hierarchy for more than four
  wires; the least number of types when `k` is not a power of two; the planar constant.
- No formalisation; no independent review.

# Real quadratic fields of extended Richaud–Degert type with class number at most six

Second package built on the ProveIt repository, this time on
`Analysis/GeneralizedRiemannHypothesis/` (commit `fb9efe1`). That directory takes as input the
theorem of `lsernau/grh-lean`: the Riemann zeta function and every Dirichlet L-function have no
zeros with real part > 1/2. The paper here takes the same input as given and has not verified it.

## Result

A squarefree d > 1 is of ERD type if d = n² + r with r | 4n (definition of Mollin–Williams).
D is the discriminant of Q(√d), h(d) its class number.

| statement | status |
|---|---|
| Thm 1.2: ERD type and D ≥ 10^10 ⟹ h(d) ≥ √D / (4 log(2√d+3) · B(D)) ≥ 183 | uses the input (only for the real character χ_D, through Lamzouri–Li–Soundararajan Thm 1.5) |
| Thm 1.3: the ERD-type fields with h ≤ 6 are exactly the 693 fields listed in §5 | uses the input |
| Thm 1.4: for D < 10^10 the lists are complete and the class numbers are as stated | unconditional (finite computation) |

| h | fields | with −n < r ≤ n | narrow type (r ∈ {±1, ±4}) | largest d |
|---|---|---|---|---|
| 1 | 43 | 38 | 16 | 1757 |
| 2 | 107 | 103 | 28 | 14405 |
| 3 | 59 | 56 | 14 | 20733 |
| 4 | 227 | 215 | 49 | 59597 |
| 5 | 62 | 60 | 15 | 94853 |
| 6 | 195 | 190 | 30 | 207917 |

By Thm 1.2 the same holds for any class number up to 182: the ERD-type fields with h ≤ 182 all
have D < 10^10.

## How the proof goes

1. `η = (n+√d)²/|r|` is a unit, so the regulator is at most `2 log(2√d+3)` (Lemma 2.1).
2. A principal ideal of norm m has a generator `(x+y√D)/2` with `D y² ≤ m(η+1/η+2)` (Lemma 2.2).
   So "the class of a prime above a split p has order ≤ H" forces a solution of
   `x² − D y² = ±4p^j`, j ≤ H, with y in a range that does not grow with d (Corollary 2.3).
3. Class number formula + LLS lower bound for L(1, χ_D) under the input ⟹ Thm 1.2.
4. Below 10^10: 1,819,414 pairs (n, r); the test of step 2 with H = 6 and primes ≤ 89 leaves
   3025 pairs = 1836 squarefree d; for 1821 of them h is the exact number of continued-fraction
   cycles, the other 15 have ≥ 5 ramified primes and so h ≥ 8 by genus theory.

## Files

- `paper.tex`, `tables.tex`, `paper.pdf` — the paper; `tables.tex` is generated from the census.
- `verify/erd_census.py` — enumeration, filter, exact class numbers, cross-checks (numpy, scipy).
- `verify/analytic_bound.py` — evaluates the bound of Thm 1.2 and its monotonicity.
- `verify/outputs/erd_census.txt`, `erd_census.json` — recorded run (90 s); the JSON has, for each
  of the 1821 fields, d, D, h, regulator, number of reduced forms, all representations (n, r),
  number of ramified primes, and h recomputed from the class number formula.
- `verify/outputs/analytic_bound.txt` — recorded output.

Reproduce:

    python3 verify/erd_census.py 1e10 6 erd_census.json 3e7 89
    python3 verify/analytic_bound.py

Arguments of the census: discriminant bound, H, output file, limit below which every survivor
is computed exactly even if genus theory would do, largest filter prime.

## Checks made by the script (not part of the proof)

- h from the cycle count against √D·L(1,χ_D)/(2R), with L(1,χ_D) from a theta series:
  maximal deviation 1.2e-13 over the 1821 fields.
- `log η / R` is a positive integer and `log η ≤ 2 log(2√d+3)` for every field.
- The cycle count reproduces the classical class numbers of Q(√d), d < 100 squarefree.
- The h = 1 list is the Mollin–Williams list of 43 fields; the h = 2 count is the 107 quoted by Mollin.
- Separately: for squarefree d < 10^6 the definition `r | 4n` and the normalized one
  (−n < r ≤ n or r = ±4n/3) give the same 11340 values of d.

## What is and is not claimed

- Thm 1.2 and Thm 1.3 depend on the unverified input. Thm 1.4 does not.
- h = 1 and h = 2 were done by Mollin and Williams (one possible exception, excluded under GRH).
  For h = 3, …, 6 I found no published lists, but Mollin's Serdica paper mentions lists
  "of various class numbers" from the 1980s and points to his book *Quadratics* (1996), which
  I could not consult. The package claims the proof and the tables, not priority.
- LLS Theorem 1.5 was read from arXiv:1309.3595v3. The correspondence between continued-fraction
  cycles and ideal classes is quoted from Cohen (Chapter 5) and Buchmann–Vollmer without
  theorem numbers. Page data of the Mollin–Williams 1990/1991 proceedings papers are taken from
  the reference lists of later papers. The Serdica reference is given by URL only.
- The filter runs in floating point only to locate candidates; every accepted solution is
  verified in integer arithmetic, and an inconclusive test keeps the pair, so rounding cannot
  cause a field to be discarded wrongly. The search over y is brute force, which is what limits
  H to 6 here.

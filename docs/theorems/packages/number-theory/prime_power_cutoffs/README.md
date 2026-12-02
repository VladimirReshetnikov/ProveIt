# A prime plus a multiple of a prime k-th power: fifth powers and the growth of the largest exception

Follow-up to the subsection "A prime plus a multiple of a prime cube or fourth power" of
the merged article in `VladimirReshetnikov/ProveIt`,
`Analysis/GeneralizedRiemannHypothesis/Article` (section `dir`, commit `b04ea03`), and to
its open question on the growth of the largest exception.

`X_k` is the set of positive integers n that are not p + m r^k with p, r prime and m >= 1
(equivalently: n - p is k-th-power-free for every prime p < n); `E(k) = max X_k`.

## Results (`paper/paper.pdf`)

| | statement | status |
|---|---|---|
| Thm 1.1(a) | The 10457 integers of `verification/exceptions_k5.txt` are in X_5, and they are all of X_5 below 59# = 1922760350154212639070. Any other element of X_5 has least nondividing prime >= 53. | unconditional |
| Thm 1.1(b) | X_5 is exactly that list; E(5) = 135795660 = 14 * 19#. | uses Dirichlet GRH |
| Thm 1.2 | If y# divides n, n <= (y+)^k + 1 and r^k does not divide n - r for all primes r <= y, then n is in X_k; for k >= 3 such n exist in every run of 2 pi(y) multiples of y#. Hence E(k) >= ((1 - o(1)) k log k)^k. | unconditional |
| Thm 1.3(a), Prop 4.2 | An element of X_k with least nondividing prime q satisfies B_q <= n <= (phi(q^k) k log q)^2; E(k) <= ((2 + o(1)) k log k)^(2k); explicit U(k) for k <= 12. | uses Dirichlet GRH |
| Thm 1.3(b) | X_k is finite and E(k) <= ((L + o(1)) k log k)^(Lk), L a Linnik exponent. | unconditional |
| Thm 1.3(c) | E(k) = ((1 + o(1)) k log k)^k. | conditional on P(a,m) << phi(m) log^2 m |
| Prop 6.1 | Explicit elements of X_k for k = 6..10 (3.6e10, 1.3e12, 4.2e14, 4.5e16, 7.3e18). | unconditional |

So log E(k) / (k log k) has lower limit >= 1 unconditionally and upper limit <= 2 under
Dirichlet GRH; the two bounds meet under the usual least-prime conjecture.

"Dirichlet GRH" is taken as given, exactly as in the source article; see
`IMPORTED_INPUTS.md` for this and every other imported statement.

## What is new relative to the source article

The article proves the cases k = 3, 4 (and rederives k = 2), remarks that each fixed
exponent leaves finitely many checks, and asks what controls the growth of the largest
exception. New here: the case k = 5 with its unconditional range, the growth law
(Theorems 1.2, 1.3, Corollary 1.4) with explicit constants for k <= 12, and the
explicit exceptions for k = 6..10.

## Limits

* The values for k = 6..10 are lower bounds only. The exact value of E(6) is a finite
  computation described in Section 6 of the paper; it was not run.
* Under GRH the exponent in the upper bound is twice the exponent in the lower bound. The
  gap is the gap between the GRH bound and the conjectured size of the least prime in a
  progression.
* An unconditional proof of X_5 = list would need least-prime bounds modulo q^5 for all q >= 53.

## Files

```
paper/paper.tex, paper.pdf        the note (tab_fifth.tex, tab_growth.tex, fig_growth.png are generated)
IMPORTED_INPUTS.md                every statement used without proof, and where
verification/census.c             C program: sieve, candidates, marking, bound checks, class walk, searches
verification/verify.py            independent checks in Python (standard library), 45 checks
verification/search_big.py        arbitrary-precision search used for k = 10
verification/run_all.sh           runs everything
verification/make_tables.py       writes the two tables of the paper from the reports
verification/make_figure.py       writes the figure (needs matplotlib)
verification/exceptions_k5.txt    the set X_5 (10457 lines: least nondividing prime, n)
verification/lower_bounds.txt     the exceptions of Prop 6.1
verification/c_report.txt         output of the C runs
verification/verify_report.txt    output of verify.py
verification/classes_report.txt   output of the class-by-class recomputation of M_q
verification/growth_table.csv     Q_k, U(k) and the exceptions of Theorem 1.2 for k = 2..12
```

## Reproduction

```
cd verification
./run_all.sh             # gcc + python3, about 12 minutes on one core, 2.5 GB of memory
./run_all.sh --classes   # optional second computation of M_q, about 25 minutes
python3 make_tables.py && python3 make_figure.py
cd ../paper && pdflatex paper && pdflatex paper
```

`verify.py` alone takes about 10 seconds and needs only `exceptions_k5.txt` and
`lower_bounds.txt`.

## How the fifth-power census is checked

1. Exact maxima M_q of least primes modulo q^5 for q <= 47: segmented sieve
   (`c_report.txt`, section 2) and, independently, a walk up every reduced class with
   Miller-Rabin (`classes_report.txt`).
2. Exceptions with q <= 31: all 172913 multiples of B_q up to M_q tested (section 3).
3. Independent of 1 and 2: direct marking of every n <= 10^9 leaves the same 10457
   integers (section 4).
4. The same C code at exponents 3 and 4 reproduces the article's tables and lists (section 1).
5. `verify.py`: no listed integer is representable (separate implementation, sieve
   lookup); the list restricts to the published sets for k = 4, 3, 2; second enumeration
   for q = 17..31; multiples of B_53 and B_59 below 59#; primorial inequality for q >= 61.

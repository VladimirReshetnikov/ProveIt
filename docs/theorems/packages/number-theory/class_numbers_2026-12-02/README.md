# Class numbers of imaginary quadratic fields from one Dirichlet L-function

Research note, 2 December 2026. One author, no independent review.

## Result

For a fundamental discriminant -d < -4, the class number h(-d) is computed by a
deterministic algorithm in d^(1/5+o(1)) bit operations, assuming the Riemann hypothesis
for the single Dirichlet L-function L(s, chi_{-d}) (Theorem 1.1 of `paper.pdf`).

The algorithm is Shanks's baby-step giant-step method with Lenstra's stopping rule:
estimate h by a truncated Euler product, which puts h in an interval of length
w = d^(2/5+o(1)); enlarge a subgroup H of the class group by prime forms in increasing
order; stop when |H| > w and output the only multiple of |H| in the interval.

What is new is the bound on the number of prime forms. Lenstra's 1982 analysis bounds it
under extra Riemann hypotheses (a Chebotarev-type bound), and later accounts use a
generating set of norm O(log^2 d), which needs Hecke L-functions. Here:

* Lemma 2.1: products of k distinct split primes with product below sqrt(d)/2 are
  distinct reduced forms, so the prime forms up to Y generate at least C(|S|, k) classes,
  S being the split primes up to Y.
* Lemma 2.2: under the hypothesis for L(s, chi_{-d}), about half of the primes up to
  d^delta split.
* Together: the rule fires before q exceeds d^delta, for every fixed delta < 1/20.

## Comparison

| method | time | hypothesis used in the analysis |
|---|---|---|
| Shanks, unconditional | d^(1/4+eps) | none |
| Booker 2006 | d^(1/4+eps), always correct | GRH for the running time |
| Shanks-Lenstra | d^(1/5+eps) | zeta function of the field, plus extra hypotheses for the number of forms |
| this note | d^(1/5+o(1)) | L(s, chi_{-d}) only |

## Limits

* The exponent 1/5 is Shanks's and the stopping rule is Lenstra's. The contribution is
  the removal of the extra hypotheses from the proof of the exponent. The number of forms
  becomes d^(o(1)) instead of polylogarithmic.
* Lenstra's sections 6 and 7 were read through an automated transcription of a scan with
  illegible exponents. The introduction of Lenstra-Pomerance 1992 mentions counting
  arguments of a related kind; that paper was not read beyond its introduction. Lemma 2.1
  may be known.
* Correctness of the output depends on the Euler product bound (Input A) with a proved
  constant. The note does not quote one.
* The proved form of the bound, C log^2(dP)/(sqrt(P) log P) with P = d^(1/5), has factor
  16.6 at d = 10^10, 3.3 at d = 10^20 and falls below 1/2 only near d = 10^30. At every
  size that can be run, the interval it gives is longer than h. The experiments therefore
  use the empirical bound 4/sqrt(P), which is not proved.
* The compositions table has four samples per size and compares with the functions
  d^(1/5) and d^(1/4), not with another implementation.

## Files

* `paper.tex`, `paper.pdf` - the note (5 pages).
* `code/classnum.py` - forms, composition, box search, Lehman factoring, the algorithm.
  Standard library only.
* `code/verify.py` - six checks; `python3 verify.py` (about half a minute) or
  `python3 verify.py --quick`.
* `code/verification_output.txt` - output of the full run: 0 failures.
* `SOURCES.md` - what was consulted and how far.

## Checks (from `code/verification_output.txt`)

* All 12,158 fundamental discriminants with 7 <= d < 40000 agree with the count of
  reduced forms; 102 random d between 10^5 and 10^8 agree.
* Largest observed sqrt(P) |log(h / h~(P))|: 1.74.
* Eight d from 10^10 to 1.5 * 10^18: f^h = 1 for 40 prime forms; same output with the
  bound 6/sqrt(P) and with P tripled; the rule fired after one or two prime forms.
* Compositions / d^(1/5) between 2.4 and 6.8 for d from 10^12 to 10^22 (26.6 at 10^10).

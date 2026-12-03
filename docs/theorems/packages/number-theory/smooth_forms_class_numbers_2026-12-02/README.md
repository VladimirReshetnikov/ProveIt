# Class numbers of imaginary quadratic fields in time L(d)^(sqrt 2 + o(1)) from one Dirichlet L-function

Research note, 2 December 2026. One author, no independent review.

## Result

For a fundamental discriminant -d < -4, a probabilistic algorithm computes the class
number h(-d) (Theorem 1.1 of `paper.pdf`):

* (a) every output is h(-d), provided the Euler product bound for L(s, chi_{-d}) (Input A)
  holds for d;
* (b) if L(s, chi_{-d}) satisfies the Riemann hypothesis, the expected running time is
  L(d)^(sqrt 2 + o(1)), where L(d) = exp(sqrt(log d log log d)).

No hypothesis on Hecke L-functions is used, and no generating set of the class group.
The earlier note of the same day (`subexp_class_numbers_2026-12-02.zip`) had the exponent
2 for the same algorithm.

## What is new

The algorithm needs a lower bound LB for the number of reduced forms whose first
coefficient is a product of factor base primes. It is used three times: |H| >= LB for
the stopping rule, LB/h for the probability of a relation, and w < LB for the length of
the Euler product. The earlier note used a binomial coefficient, which is about the square
of the truth on the relevant scale.

* Proposition 2.4. Under the Riemann hypothesis for L(s, chi_{-d}), with Y = L(d)^c, at
  least sqrt(d) L(d)^(-1/(4c) - o(1)) reduced forms have a first coefficient that is a
  squarefree product of split primes up to Y. Proof: a pigeonhole argument over
  thresholds (Lemma 2.3), applied in stages to disjoint pools of primes, each stage
  leaving a budget x^eta.
* Lemma 2.5. A knapsack recursion on rounded logarithms gives a number LB that is a valid
  lower bound without any hypothesis and is of the order of Proposition 2.4 under the
  hypothesis.
* With c = 1/(2 sqrt 2) the three costs (relations, linear algebra, Euler product) are all
  L(d)^(sqrt 2 + o(1)).

## Comparison

| method | time | hypothesis used in the analysis |
|---|---|---|
| Hafner-McCurley 1989 (class group) | L(d)^(sqrt 2 + o(1)) expected | GRH, including Hecke L-functions |
| Biasse-Erukulangara (class group) | L(d)^(3/sqrt 8 + o(1)) expected | GRH |
| earlier note (class number) | L(d)^(2 + o(1)) expected | L(s, chi_{-d}) only |
| this note (class number) | L(d)^(sqrt 2 + o(1)) expected | L(s, chi_{-d}) only |

## Limits

* Only the class number is computed, not the group structure.
* The algorithm is that of the earlier note; this note improves one bound in it.
* Sharp lower bounds for smooth integers are classical, and counting smooth elements to
  bound a subgroup from below is known for (Z/nZ)^* (Konyagin-Pomerance, cited from
  memory). The claim is the version for split primes under one L-function, in a form a
  program can certify, "as far as we know".
* Correctness depends on Input A with a proved constant, which the note does not quote.
  The experiments use the empirical bound 4/sqrt(P), which is not proved.
* The experiments stop at d < 10^15 with factor bases of a few dozen primes. They test
  the implementation and the lemmas, not the running time L(d)^(sqrt 2 + o(1)).

## Files

* `paper.tex`, `paper.pdf` - the note (6 pages).
* `code/subexp.py` - as in the earlier note, plus `smooth_lower_bound` (Lemma 2.5),
  `smooth_count_exact`, and a choice of Y by estimated running time.
* `code/classnum.py` - form arithmetic and the baby-step giant-step method, unchanged.
* `code/verify.py` - six checks; `python3 verify.py` (about 2.5 minutes) or
  `python3 verify.py --quick`.
* `code/verification_output.txt` - output of the full run: 0 failures.
* `SOURCES.md` - what was consulted and how far.

## Checks (from `code/verification_output.txt`)

* Knapsack bound <= exact count <= h for 3556 discriminants below 12000 and 52 random ones
  up to 10^12 (least ratio of bound to exact count 0.56 and 0.80). 785 signed products of
  split primes are distinct reduced forms with the expected first coefficient.
* Pigeonhole lemma on 176 random sets of primes: holds, least ratio 1.17.
* All 817 fundamental discriminants with 300 <= d < 3000: 787 certified answers, all
  correct (699 with the binomial bound); the other 30 answers were correct too.
* 61 random discriminants from 10^5 to 10^15: all certified, all correct.
* With the knapsack bound the Euler product is 2^3 to 2^9 times shorter and the factor
  base up to 5 times smaller, on six discriminants from 10^6 to 10^14.
* For d near 10^20 ... 10^100, log(X/LB)/(u log u) is 1.01 to 1.38 for the knapsack bound
  and 1.79 to 2.16 for the binomial bound.

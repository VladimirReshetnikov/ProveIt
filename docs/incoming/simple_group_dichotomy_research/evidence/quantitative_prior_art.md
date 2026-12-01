# Quantitative support obstruction: dependency and novelty audit

Checked on 30 November 2026. This is a bounded primary-source search, not a certification of mathematical priority.

## Result proved in this session

For every group G and every field K of prime characteristic p, any scalar group-algebra witnesses ab = 1 ≠ ba with support sizes m,n satisfy, on writing N=m+n+2,

    log p ≤ 4 N(N+1) 2^N [log(mn+3) + 2(N+7) log(N+1)].

Consequently their combined support size s=m+n obeys

    s ≥ (log log p)/log 2 − O(log log log p),

with an absolute implicit constant. The proof is in `quantitative_support.tex`. The degree-two encoding uses auxiliary variables U,V and equations U−q=0, UV−1=0, where q is one nonzero coefficient of ba−1. The displayed estimate is a direct specialization of a published arithmetic Nullstellensatz. It is not claimed to be optimal.

## Closest prior work and precise attribution boundary

1. **Tullio Ceccherini-Silberstein, Michel Coornaert, Xuan Kien Phung**, *First-order model theory and Kaplansky’s stable finiteness conjecture for surjunctive groups*, Groups, Geometry, and Dynamics 19(2) (2025), 495–503, DOI 10.4171/GGD/885. Primary full text: <https://ems.press/content/serial-article-files/51166>. Publisher issue: <https://ems.press/journals/ggd/issues/2305>.

   Theorem 2.3 states the characteristic-zero to sufficiently-large-prime-characteristic transfer of any first-order field sentence. Lemma 3.1 explicitly writes the bounded-support matrix relation AB=I≠BA as a first-order sentence depending on a finite multiplication table. Applying these to the negation of the counterexample sentence and using characteristic-zero direct finiteness already gives qualitative finite-prime exceptions for fixed supports. Combining with finitely many multiplication-coincidence patterns gives uniformity in support cardinality and in the group. We should not advertise this qualitative mechanism as new.

2. **Nidhal Mghirbi, Seth Douglas**, *Kaplansky’s conjectures fail for torsion-free hyperbolic groups in positive characteristic*, arXiv:2611.04599v1 (3 November 2026). Primary full text: <https://arxiv.org/html/2611.04599v1>; PDF mirror inspected: <https://borowiecki.dev/pdf/2611.04599>.

   Proposition 8.3 explicitly uses a finite product-collision partition and the Nullstellensatz for bounded-support zero divisors while the groups vary with the prime. Clearing denominators gives an integer excluding all but finitely many characteristics. This supplies a particularly close varying-group precedent for the qualitative argument. It does not provide the explicit arithmetic support-size estimate above.

3. **Ken Dykema, Timo Heister, Kate Juschenko**, *Finitely presented groups related to Kaplansky’s Direct Finiteness Conjecture*, author manuscript dated 24 November 2014, arXiv:1112.1790. Primary PDF: <https://web.ma.utexas.edu/users/juschenko/files/Dykema-Juschenko-Heister.pdf>.

   This paper develops universal one-sided-invertibility groups and studies prescribed support-rank pairs using product partitions. It is a precedent for organizing direct-finiteness questions by finite support data. Searches within its full text found no occurrence of “prime” or “Nullstellensatz” and no quantitative large-characteristic support estimate. The claim of absence is limited to this inspected version.

4. **Teresa Krick, Luis Miguel Pardo, Martín Sombra**, *Sharp estimates for the arithmetic Nullstellensatz*, Duke Mathematical Journal 109(3) (2001), 521–598, DOI 10.1215/S0012-7094-01-10934-4. Primary preprint: <https://arxiv.org/pdf/math/9911094>. Author version: <https://www.maia.ub.edu/~sombra/publications/arith-nss/maino.pdf>. Author bibliography: <https://www.maia.ub.es/~sombra/publications.html>.

   Theorem 1 gives an integer ideal certificate with logarithmic height at most

       4 N(N+1) d^N [h + log r + (N+7) d log(N+1)].

   Here N is the number of variables, r the number of equations, d their maximum degree, and h their maximum logarithmic coefficient height. Its proof, equation (3.6), confirms the factor d·log(N+1) in the printed last term. In our application d=2, h=0, r≤mn+3, N=m+n+2. Bibliographic volume, year, and pages were independently checked against the author bibliography; DOI and issue number are also cited in primary research sources.

## Correctness points independently checked

- The fixed support positions are taken from an actual group. Every complex solution to their coefficient equations would contradict characteristic-zero direct finiteness. One must not assume every abstract partition is group-realizable.
- If all abstract partitions are enumerated for a computable qualitative exception set, retain precisely those whose rational polynomial ideal is the unit ideal. Rational Gröbner-basis computation decides this without deciding group realizability. Actual partitions are always retained.
- Each monomial x_i y_j occurs at most once in a coefficient polynomial, so coefficients have absolute value at most one. The two auxiliary variables preserve degree two.
- A characteristic-p solution makes the nonzero integer certificate vanish; hence p divides that integer. A bound for one actual pattern suffices for the universal numerical bound. Multiplying certificates for all partitions would unnecessarily worsen that bound.
- The result concerns scalar witnesses over arbitrary fields, and therefore combined memory of a scalar linear cellular automaton and a scalar linear cellular left inverse. It does not give the same claim for arbitrary nonlinear automata.

## Bounded search record

Queries included:

- `"direct finiteness" "bounded" "supports"`
- `"Kaplansky" "support" "characteristic" "Nullstellensatz"`
- `"group algebra" "directly finite" "large primes"`
- `"Kaplansky" "log log"`
- `"Kaplansky" "support" "sufficiently large characteristic"`
- `"direct finiteness" "sufficiently large" "characteristic"`
- `"direct finiteness" "bounded support"`
- `"group rings" "bounded support" "primes"`
- `"direct finiteness" "compactness"`
- `"Kaplansky" "Nullstellensatz" "bound"`
- `"direct finiteness" "support" "primes"`
- `"directly finite" "characteristic" "bounded"`
- `"direct finiteness" "Krick"`
- `"Kaplansky" "Sombra"`
- `"direct finiteness" "support" "log" "characteristic"` (recent-source check)
- `"direct finiteness" "bounded-support"` (recent-source check)

No inspected primary source or targeted result stated the displayed uniform numerical bound or the particular lower bound with leading coefficient 1/log 2. This supports presenting it as a rigorously derived quantitative extension with explicitly documented dependencies. It does not support an unqualified claim of first discovery or a breakthrough classification.

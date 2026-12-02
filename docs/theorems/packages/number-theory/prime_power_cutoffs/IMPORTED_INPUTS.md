# Imported inputs

Everything not proved in `paper/paper.tex` is listed here, with where it is used.

## 1. Dirichlet GRH (taken as given)

The Riemann hypothesis for the Riemann zeta function and for every Dirichlet L-function.
The source article (`Analysis/GeneralizedRiemannHypothesis/Article` in
`VladimirReshetnikov/ProveIt`, commit `b04ea03`) takes it from the Lean development
`lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`. This note does
the same and does not examine that development.

It is used only through item 2, and only in the statements marked "uses Dirichlet GRH":
Theorem 1.1(b), Theorem 1.3(a), Proposition 4.2, and the middle bound of Corollary 1.4.

## 2. Least prime in a progression under GRH

Lamzouri, Li, Soundararajan, *Conditional bounds for the least quadratic non-residue and
related problems*, Math. Comp. 84 (2015) 2391-2412, Corollary 1.2, in the corrected form
(corrigendum Math. Comp. 86 (2017) 2551-2554; arXiv:1309.3595v3): under GRH, for every
modulus m > 3 and every a coprime to m, the least prime p = a (mod m) is at most
(phi(m) log m)^2.

This is item (b) of the article's theorem "Published implications" (`dir:thm:published`).
Applied here to m = q^k.

## 3. Published results quoted for comparison (not used in proofs)

* Lee, O'Clarey (doi:10.1007/s00013-026-02275-6, arXiv:2605.02426v1): X_2 = {1,2,3,4,5,8,24} under GRH.
* Campbell (arXiv:2609.14714v2): the same unconditionally, as reported in the article.
* The article's theorems on cubes (62 exceptions, largest 10500) and fourth powers
  (811 exceptions, largest 1561560), relative to Dirichlet GRH. The programs of this note
  reproduce both lists and the article's tables of least-prime maxima; the fifth-power
  list restricts to them.

## 4. Classical unconditional inputs

* Prime number theorem in the form theta(x) ~ x: asymptotic statements only
  (Theorem 1.2(c), Theorem 1.3).
* Rosser, Schoenfeld, Illinois J. Math. 6 (1962) 64-94, inequality (3.16):
  theta(x) > x(1 - 1/log x) for x >= 41. Used in Lemma 4.1 for the thresholds Q_k of
  Proposition 4.2. `verify.py` confirms the inequality numerically for 41 <= x <= 2*10^6
  (check D3); this is a sanity test, not a proof.
* Bertrand's postulate: the tail of the primorial inequality in the proof of Theorem 1.1(b).
* Linnik's theorem, P(a,m) <= C m^L; L = 5.18 by Xylouris, Acta Arith. 150 (2011) 65-91
  (L = 5 in his dissertation). Used only in Theorem 1.3(b).

## 5. Conjecture (used only in Theorem 1.3(c), which is stated as conditional on it)

P(a,m) <= C phi(m) log^2 m for prime powers m. Not assumed anywhere else.

## 6. Primality testing in the programs

* `census.c`: Miller-Rabin with the first 5, 6, 7 or 12 primes as bases, according to the
  size of n; deterministic below 2152302898747, 3474749660383, 341550071728321 (Jaeschke,
  Math. Comp. 61 (1993) 915-926) and below 318665857834031151167461 > 2^64 (Sorenson,
  Webster, Math. Comp. 86 (2017) 985-1003).
* `verify.py`: sieve lookup below 1.4*10^8; above that, Miller-Rabin with the first 13
  primes, deterministic below 3317044064679887385961981 (Sorenson, Webster). All inputs
  are below 5*10^21.

A compositeness verdict from Miller-Rabin is always correct; only primality verdicts rest
on these theorems. A statement "n has no representation" uses compositeness verdicts
only. A statement "n is representable" uses one primality verdict; for n <= 10^9 at
exponent 5 it is also confirmed by the marking run, whose only primality source is the
sieve of Eratosthenes.

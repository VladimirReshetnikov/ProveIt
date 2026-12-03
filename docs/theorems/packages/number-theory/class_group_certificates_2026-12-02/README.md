# Class groups of imaginary quadratic fields without a generating set, II

Genus theory in the injectivity test, certificates, and discrete logarithms.
Research note, 2 December 2026. One author, no independent review.

## Results

Notation: L(d) = exp(sqrt(log d log log d)); r_l is the l-rank of the class group Cl;
rho_odd = sum over the odd primes l dividing h of l^(r_l - 1). If the odd Sylow subgroups
are cyclic, rho_odd is the number of odd prime divisors of h.

* Theorem 1.1 (structure). The class group algorithm of the earlier note
  (`class_group_structure_2026-12-02.zip`) had the term rho = sum over all l of
  l^(r_l - 1), and the 2-rank is one less than the number of prime divisors of d. For
  l = 2 the test is now linear algebra over F_2 on the sets of ramified primes attached to
  ambiguous forms (Lemmas 2.1 and 2.2), so rho becomes rho_odd.
* Theorem 1.2 (certificates). A certificate is the factorisation of d, invariants
  n_1 | ... | n_r with the factorisation of N = prod n_i, and generators. A deterministic
  verifier checks orders and independence (no hypothesis), then checks that N lies in an
  interval of ratio below 2 around the Euler product truncated at P = O(log^4 d). If the
  Euler product bound for L(s, chi_{-d}) holds, acceptance implies that the certificate
  is the class group. Time: (1 + rho_odd)(log d)^O(1).
* Theorem 1.3 (relations among given classes). For forms u_1, ..., u_m the lattice of all
  x with prod u_j^x_j = 1 is computed exactly; in particular the order of a class, a
  discrete logarithm, and the decision that a class is not a power of another. Correct
  with no hypothesis. Expected time (L(d)^(sqrt 2) + rho_odd) L(d)^(o(1)) under the Riemann
  hypothesis for L(s, chi_{-d}) alone; no Euler product is computed.

## Limits

* rho_odd is not known to be small in general; no bound for l^(r_l), l odd, better than a
  power of d is known to me. The verifier is polynomial only when rho_odd is.
* Under GRH including Hecke L-functions, verification of class numbers in NP and co-NP is
  reported for Thiel (via Lagarias's paper, of which only a passage was seen); there the
  generating set gives the upper bound for h. Here a subgroup gives the lower bound and
  the Euler product the upper bound. The two are not compared in detail.
* A discrete logarithm that is returned can be checked anyway; what the certified lattice
  adds is exact orders and the answer "not a power".
* Lemma 2.1 is classical genus theory; the proof in the note is a sketch, and the
  statement is checked exhaustively for 1731 discriminants.
* Soundness of the verifier and correctness of the class group depend on the Euler
  product bound with a proved constant, which the notes do not quote. The code uses the
  empirical bound 4/sqrt(P), with which the verifier needs P = 256.
* In the code the verifier factors the invariants itself and uses Miller-Rabin with fixed
  bases (deterministic below 3.3 * 10^24) for primality.
* The experiments stop at d < 2 * 10^13 and do not show running times.

## Files

* `paper.tex`, `paper.pdf` - the note (5 pages).
* `code/classgroup.py` - genus vectors, the two dependence tests, certified relation
  lattices, structure, orders, discrete logarithms, certificates and their verifier, and
  brute-force routines for the checks.
* `code/subexp.py`, `code/classnum.py` - unchanged from the earlier notes.
* `code/verify.py` - six checks; `python3 verify.py` (about 3 minutes) or
  `python3 verify.py --quick`.
* `code/verification_output.txt` - output of the full run: 0 failures.
* `SOURCES.md` - what was consulted and how far.

## Checks (from `code/verification_output.txt`)

* Genus theory for all 1731 fundamental discriminants with 300 <= d < 6000: 2^(t-1)
  classes of order at most 2, sets of primes distinct modulo S_0, additive on 17310 pairs;
  the linear-algebra test equals enumeration on 6924 families.
* Class groups of the same discriminants and of six with odd rank >= 2 equal brute force.
* Discriminants with 7 to 12 prime factors: 1 or 2 products tested, against 64 to 2049
  with enumeration; for d = 14841476269620 the group is (Z/2)^10 x Z/1182.
* 314 certificates accepted; 945 tampered certificates rejected; verifier uses P = 256.
* 70 discriminants: orders, logarithms, membership (25 yes, 45 no) and relation lattices
  of three classes equal brute force.
* Five discriminants from 10^9 to 1.2 * 10^13: orders verified directly, planted
  logarithms recovered.

# Independent audit of rectangular integral Gram factorization

Reviewed research/anthropic/lattice_factorization_notes.md on 2026-11-30. The following is a mathematical review conditional on the imported unit-vector oracle. It does not independently validate the repository's large formalization or certify priority.

## Verdict

The square theorem and the rectangular extension are mathematically sound as stated, subject to interpreting runtime as bounded-error quantum listing with exactly checked outputs and probabilistic completeness. No correctness gap was found in the saturation, complement, gluing, LLL height bound, or row-equivalence arguments.

## Minimal imported dependency: the promised RotationTheorem suffices

The main reduction does not need the stronger UnitVectorsFromGramTheorem. I checked the exact definitions in Cases.lean: orthonormalBasisOfRotation (lines 126--133) has promised inputs Q=B^T B for B in GL_r(Z), and asks for an integer U in GL_r(Z) satisfying U^T Q U=I. RotationTheorem (lines 438--443) asserts one uniform quantum program, fixed constants c and outputDegree, and success probability at least 2/3 within 2^(c log_2(r)^2) beta^c steps. The output entries have polynomially many words in beta.

Fix the promised program and its constants, and run it with an explicit timeout at that bound on every candidate positive integral Gram matrix Q. Parse any available output, and accept only an exactly verified integer U with U^T Q U=I and detU=+/-1. On promised inputs the success probability is at least 2/3. On nonstandard inputs such a certificate cannot exist, so acceptance is impossible. No behavior or termination promise on nonstandard inputs is needed because the wrapper imposes its own timeout. Independent fresh runs amplify the chance of finding a certificate for each standard candidate.

Given an accepted U, its columns are an orthonormal basis of the lattice with Gram Q. The explicit coordinate isometry sends a coordinate column z to U^(-1)z=U^T Q z. Restrict this map to the known coordinates of the original L to obtain the integer factor. The determinant verification is harmless and matches the imported statement; for positive integral Q it also follows from detQ*(detU)^2=1. Handle rank zero directly rather than invoking a theorem quantified only over ranks at least one.

This is an exact-witness reduction from a promise search problem to one-sided recognition. The known positive-instance success bound is all that is used. UnitVectorsFromGramTheorem remains an optional alternative route, not a necessary premise.

## Primitive saturation and complement

Given B: L -> Z^(n+c), pull back the primitive saturation P=(span_Q B(L)) intersect Z^(n+c). P is an integral rank-n lattice containing L. Pairing its elements with L is integral, hence P lies in L*. If [P:L]=h, then detP=Delta/h^2=d is a positive integer.

For completeness, here is a proof of the complement discriminant identity that avoids treating it as a black box. Let U=Z^(n+c), K=P^perp intersect U, and write orthogonal projection to P_Q as pi_P. The map

U/(P direct-sum K) -> P*/P,  u -> pi_P(u) mod P

is injective: a projection in P implies that u minus that projection lies in K. It is surjective because a functional P->Z extends to U->Z (P is primitive, hence a direct summand as a free abelian group), and unimodularity of U represents the extended functional as inner product with an element u of U. Therefore [U:P direct-sum K]=detP=d. The same argument, using primitivity of K, gives detK=d. K is primitive since an integer multiple of a vector orthogonal to P is orthogonal to P.

The actual ambient lattice U is thus one integral unimodular overlattice of P direct-sum K, of index d. Its inclusion is recovered by the discriminant-subgroup enumeration. This proves the needed completeness.

## Candidate gluings need not preserve primitivity

The algorithm enumerates all integral unimodular overlattices of P direct-sum K, including some in which P is no longer primitive. This is harmless. Restriction of any isometry M -> Z^(n+c) to the original L is still a valid integral Gram factor. Such cases can duplicate other candidates, and exact row canonicalization removes duplicates. No primitivity check is needed for validity; only the actual primitive candidate is needed for completeness.

## LLL height bound

Let g_i be squared Gram--Schmidt lengths of a size-reduced LLL basis with delta=3/4. The Lovasz condition gives g_(i+1)>=g_i/2. Every prefix product product_(j<i)g_j is the Gram determinant of independent lattice vectors, hence a positive integer and at least one. For m=c-i+1,

d >= g_i^m 2^(-m(m-1)/2),

so g_i <= 2^((m-1)/2)d^(1/m) <= 2^(c/2)d. Size reduction then gives

||b_i||^2 <= [1+(i-1)/4] 2^(c/2)d <= c 2^c d.

Cauchy--Schwarz bounds the absolute values of off-diagonal Gram entries by the same M=c2^c d. This is an existence bound; the algorithm need not compute an LLL basis of an unknown complement. Enumerating all symmetric integral matrices in the box and keeping the positive definite matrices with determinant d is complete. The count is (2M+1)^(c(c+1)/2), giving the claimed O(c^3+c^2 log(Delta+1)) exponent.

## Discriminant enumeration and bit complexity

An order-a finite group needs at most floor(log_2 a) generators. Enumerating padded tuples from a discriminant group of order Delta costs at most Delta^(floor(log_2 Delta)); redundancy is acceptable. The gluing group has order d^2 and the required subgroup has order d, giving d^(2 floor(log_2 d)) tuples. Both contributions are absorbed by 2^O(log^2(Delta+1)).

All representatives of L*/L can be chosen with common denominator Delta. The HNF of the integer generator columns Delta*I and Delta*x_i produces a basis of each inverse-image lattice after division by Delta. Standard determinant/minor bounds show polynomial coordinate bitlength. The next gluing step uses the determinant d^2 of the direct-sum Gram matrix as a common denominator. Exact change-of-basis computations and the final restriction to L have polynomial bit complexity in the working input lengths. Polynomial dependence on c is absorbed by the displayed 2^O(c^3) factor; dependence on n is already polynomial in beta.

The product of the candidate counts adds their logarithms. Amplifying the unit-vector oracle over an explicit upper bound N on the total number of candidates adds O(log(N/delta)) repetitions, absorbed by the displayed bound and a logarithmic dependence on failure probability.

## Soundness and equivalence

In an integral positive definite rank-r lattice, distinct norm-one vectors up to sign are orthogonal. r verified sign pairs therefore give an orthonormal lattice basis, since every lattice vector has integral inner products with that basis. Even an unsuccessful oracle execution cannot falsely certify a nonstandard lattice if its output is verified exactly.

The integer orthogonal automorphisms of Z^(n+c) are exactly signed row permutations. Consequently making each nonzero row start with a positive first nonzero entry, then lexicographically sorting all rows (including zeros), is a canonical form for precisely the equivalence relation in the theorem. Different orthonormal bases of the same candidate M always produce the same canonical factor.

Every factor has |B_ij|<=sqrt(G_jj). Hence its encoding length is polynomial in the input length and output dimension. A single standard candidate yields at most one equivalence class; the total output count is bounded by the candidate count.

## Recommended wording clarifications

1. State that the algorithm lists equivalence classes under signed row permutations, not arbitrary right GL_n(Z) changes; the input basis of G is fixed.
2. Distinguish exact soundness from probability at least 2/3 of completeness. An empty output on one run is not a deterministic impossibility certificate.
3. Handle c=0 separately by the rank-zero complement of determinant one, and Delta=1 by the empty generator tuple.
4. Explain that 'polylogarithmic codimension' means c <= (log n)^A for a fixed A. The resulting runtime is quasipolynomial; the exponent can depend on A and the fixed determinant-growth constant.
5. Credit classical lattice gluing and HNF/SNF algorithms. The proposed contribution is the quantitative transfer from the newly assumed unit-vector algorithm, not the gluing correspondence itself.


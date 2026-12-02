# Proof scope and audit

## Accepted arithmetic premises

1. ProveIt's rank-pattern theorem realizes every Boolean quadratic plus a decomposable cubic as all constituent ranks, with full BSD over every subfield. The present construction uses only the quadratic q(x,y)=x·y.
2. The same source's local factorization bounds the effective constituent-pattern dimension of a fixed elliptic curve by 3 plus twice the number of odd bad primes.

Both premises are treated as correct as requested. Their upstream web catalog dependencies are identified in the source map; no independent proof of Goldfeld or BSD is claimed.

## Proof checks

- Uniform field sampling is identified with uniform sampling of every subspace of the specified dimension, not just graph subspaces.
- Characteristic-two Fourier pairing uses symmetric matrices including their diagonals. The coefficient transform is 2^(-m rank A).
- Conditioning on independent columns is charged separately in total variation.
- The sign of the rank fluctuation is the negative of the normalized quadratic Gauss sum.
- Complement duality uses the ambient hyperbolic Gauss sign +1. It preserves uniform measures on complementary Grassmannians.
- The census includes zero-dimensional quotient endpoints, where the negative sign has probability zero.
- Moment convergence has an independent uniform tail bound; it is not inferred from total variation alone.
- Fixed-curve concentration states an exact probability for quotient surjectivity and only a bound for proportional rank. It does not claim high-moment convergence.
- Centering at half the field degree is explicit. Centering by the exact mean preserves the weak limits but does not preserve atomic total-variation distance in general.
- The known quadratic-weight and parity-conditioned matrix laws are credited to their classical sources.

## Computational verification

The exact Python program compares closed formulas against independent enumeration of:

- every subspace in each Grassmannian in dimensions 0, 2, 4, and 6;
- every zero-constant quadratic Boolean polynomial in 0 through 5 variables;
- exact rational middle-dimensional moments through order 12.

All comparisons passed. The recorded JSON contains exact integer counts and numerator/denominator pairs where applicable. The program does not construct elliptic curves or certify BSD. Infinite products in the plotting data are numerical illustrations, not interval-certified constants; the paper defines them exactly and proves convergence.

## Formal status

The deliverable contains complete human-readable proofs, exact finite verification code, and a formalization roadmap. It contains no claimed Lean-checked theorem. Historical priority remains subject to specialist literature review.

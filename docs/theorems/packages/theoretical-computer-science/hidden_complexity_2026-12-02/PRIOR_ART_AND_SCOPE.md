# Prior art and scope

## Snapshot

All ProveIt inputs are pinned to commit
`32c005025df9c00675e0ad566e1e9a67ec246f94`, read on 2 December 2026.
The full `docs/theorems/README.md` and `RESULTS.md` were screened, and the
relevant original packages and `web` statements were read. The index reports
229 research packages, including 91 in theoretical computer science.

The user explicitly instructed that the repository's claimed results be
assumed correct. The report uses those claims as premises and does not
present their assumed status as independent verification.

## Existing ingredients and proposed advances

1. **Succinct star-tensor conversion.** The existing
   `tensor_order_universality` package already proves arbitrary finite-poset
   embeddings and a positivity-to-conversion transfer using every pairwise
   wire. Our new contribution is a star-only squared Vandermonde mask,
   a Boolean-cube realization, a polynomial-size computational reduction,
   and a quantified polynomial-bit rate gap. The hardness is for succinct
   expressions, not for explicitly expanded dense arrays.
2. **Fixed Markov return histories.** The existing
   `proveit_complexity_2026-12-02/papers/return_probabilities.tex` fixes the
   first two returns and proves later-return hardness. Our new construction
   fixes all individual-state returns up to any prescribed finite horizon,
   and even subpolynomially growing horizons. Closed-walk transport
   cancellation is an established idea; the new contribution is the
   construction together with its exact exponent and constrained smooth
   lower-bound argument. The hard scalar is the average return from a
   uniformly selected initial state.
3. **Twisted XOR convolution.** The quasi-Clifford normal form and the
   reduction of multiplication to matrix blocks are classical. The catalog's
   semisimple-algebra theorem already implies the asymptotic tensor-rank
   formula after that decomposition. Our new synthesis is the total-operation
   two-scale estimate, including the Fourier lower bound, the sharp
   logarithmic transition, and the scalar-statistic corollary.

## Targeted external searches

Both available search systems were used for variants of:

- asymptotic tensor restriction / conversion and coNP / NP hardness;
- Clifford algebra multiplication and computational complexity;
- Markov return probabilities, orthogonal matrix products, and arithmetic
  complexity.

Relevant primary references confirmed include:

- Hastings and O'Donnell, *Optimizing Strongly Interacting Fermionic
  Hamiltonians*, 27 September 2022, Proposition 2.15:
  https://www.cs.cmu.edu/~odonnell/papers/fermions.pdf
- Wlodarczyk, *Clifford Algebras Meet Tree Decompositions*:
  https://arxiv.org/abs/1609.07134 and DOI 10.1007/s00453-018-0489-3.
- Christandl, Vrana, and Zuiddam, *Universal points in the asymptotic spectrum
  of tensors*, as listed in the STOC 2018 proceedings:
  https://acm-stoc.org/stoc2018/toc.html

No equivalent statement of the three main results was identified in the
searched material. This is a scoped novelty assessment, not a certification
of worldwide priority. The report does not claim to resolve an independently
established prominent open problem.

## Proof and computation status

The new deductions have full human-readable proofs. All three arguments
received independent reviews within this work. The star construction also
has two separately implemented exact-arithmetic checkers.
The final report describes exact computational checks and their limits.
There is no Lean, Rocq, or other proof-assistant certification of these new
results. Finite verifiers check construction identities; they do not prove
the imported asymptotic theorems or replace the written arguments.

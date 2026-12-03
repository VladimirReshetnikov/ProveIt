# Sources and dependency ledger

The source results are accepted as requested. Only two repository packets
are direct dependencies of the proved theorems. The other supplied
repositories were inspected while selecting research directions.

## Direct dependency of the arithmetic paper

**ProveIt**, commit
860172dd99a093378ccbfb356b77fad79834c8db.

[A sharp classification of minimal elliptic-curve rank patterns in real multiquadratic extensions](https://github.com/VladimirReshetnikov/ProveIt/blob/860172dd99a093378ccbfb356b77fad79834c8db/docs/theorems/packages/multiquadratic_rank_patterns/rank_patterns.tex).

The relevant source labels are **prop:rigid** and **thm:main**, printed as
Proposition 3.2 and Theorem 1.1 in the inspected source. Labels are the
stable identifiers.

- **P1, root-number rigidity.** The root-number exponent on the character
  space of a real multiquadratic extension has the form Q+ABC, with Q of
  Boolean degree at most two and A,B,C homogeneous linear forms.
- **P2, simultaneous realization.** For each r>=1 and c in {0,1}, a single
  source curve E_(r,c) realizes every such pattern with q(0)=c as both
  analytic and algebraic twist ranks, in infinitely many collectively
  linearly disjoint real multiquadratic extensions, with full BSD over
  every intermediate field.
- **Source follow-up question (ii).** Determine the exact possible
  integer weights of Q+ABC. The first paper answers this question and
  carries the answer through P2.

The source's realization argument imports OpenAI family 006 (Goldfeld's
analytic density theorem and the 2-converse) and family 002 (the exact
BSD formula from low Selmer corank). They are transitive dependencies,
accepted through the inspected ProveIt theorem. They are not re-proved
or re-verified in this archive.

The finite bias classification, extremal support argument, reconstruction
algorithm, decision-tree lower bound, and Gauss-sum evaluation are proved
in the new paper. Ordinary character decomposition relates the finite
weights to ranks over the intermediate fields.

## Direct dependency of the operator paper

**OpenAI math**, commit
3344da59991ed94f9ba711217b29c1d760badfa6.

[The complete Crouzeix theorem: optimal similarity and a common positive boundary representation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-complete-Crouzeix-theorem-September-23-2026/build/main.tex),
family 325.

The accepted input is the complete finite-matrix holomorphic inequality

    ||G[A]|| <= 2 max_(z in W(A)) ||G(z)||,

including matrix-valued G. In the source, the pertinent holomorphic
conclusion appears with label **eq:hilbert-holomorphic**, following
**cor:hilbert**. The new paper states its tensor ordering explicitly.

The operator Hermite--Genocchi identity, all-order estimate, sharpness
example, Frobenius bounds, nuclear-norm contractions, and Taylor
remainders are proved in the new paper.

## Other supplied repositories inspected

| Repository | Inspected commit | Role in this archive |
| --- | --- | --- |
| [Anthropic formal-math](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336) | 487d55985d80f85f6b749248c513ec43eae38336 | Candidate research directions; no theorem used as a dependency |
| [AxiomMath erh-totally-real](https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301) | c578e9b1b80b7d649bde82eb8f0ff02d176ae301 | Checked stated scope; no ERH assumption used in either proof |

## Neighboring primary literature

The papers contain the full bibliographies. Particularly relevant:

1. C. Carlet, *Boolean Functions for Cryptography and Coding Theory*,
   Cambridge University Press, 2021.
   [Author's manuscript](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf).
2. K. Khoruzhii, P. Gelss, S. Pokutta,
   *The Weight Distribution of the Third-Order Reed--Muller Code of Length 2048*,
   2026. [arXiv:2607.02365](https://arxiv.org/abs/2607.02365).
   General cubic weight distributions and classical coset theory are
   broader antecedents; this archive treats a decomposable-cubic
   arithmetic promise and its rank queries.
3. M. Crouzeix and D. Kressner,
   *A bivariate extension of the Crouzeix--Palencia result with an application
   to Frechet derivatives of matrix functions*, 2020 preprint / 2025 journal.
   [arXiv:2007.09784](https://arxiv.org/abs/2007.09784);
   [DOI](https://doi.org/10.1080/03081087.2025.2450490).
4. M. Crouzeix and C. Palencia,
   *The numerical range is a (1+sqrt(2))-spectral set*, 2017.
   [DOI](https://doi.org/10.1137/17M1116672).
   Substituting its bound for the accepted source gives 1+sqrt(2) in
   place of 2 in the new upper estimates.
5. D. Palitta, M. Schweitzer, V. Simoncini,
   *Sketched and truncated polynomial Krylov methods: evaluation of
   matrix functions*, online 2024 / 2025 volume.
   [DOI](https://doi.org/10.1002/nla.2596).
   This work already combines Hermite--Genocchi and Crouzeix arguments
   for a divided difference with one matrix node and other scalar nodes.

The attribution above is part of the result, not an optional caveat:
these deductions should be evaluated against their existing mathematical
context. A targeted search cannot establish global priority.

## Verification boundary

These are human-readable proofs with exact finite diagnostics. They are
not accompanied by new compiled Lean proofs. No supplied source theorem
has been independently verified here, and no claim is made that the
finite programs construct arithmetic realizations or calculate ranks
of explicit elliptic curves.

Hashes of the two directly used upstream source files identify the
inspected text. The upstream files themselves are not redistributed.

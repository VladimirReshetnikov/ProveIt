# Source review and dependency ledger

Reviewed 3 December 2026 for the PanelPatch manuscript.

## Accepted inputs

The user asked that the claimed results in ProveIt be assumed correct.
This paper follows that premise. It uses the full rectangular multiplication
upper law and the existing BranchWood storage/update theorem. The new
selected-storage access bound, sparse certificate assembly, sandbox
contract, and complexity comparisons are proved in the manuscript.

The exact rectangular law is in the **web** subtree, not inferred solely
from the square exponent:

https://github.com/VladimirReshetnikov/ProveIt/blob/f4dbaf5eec9db18771d7d238a7f645de3ee6fb0b/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md

For descending exponents x >= y >= z > 0:

    rho(x,y,z) = x+y + max(0,(x+y)*z-x*y)^2/(4*x*y*z).

The catalog links OAI.LinearAlgebra.SpectralBooks.rectangular_exponent
in OpenAI/math commit 3344da59991ed94f9ba711217b29c1d760badfa6.
No new upstream Lean build was performed. The paper uses upper bounds only.

## Existing designs examined in detail

All ProveIt paths below are pinned to
f4dbaf5eec9db18771d7d238a7f645de3ee6fb0b.

1. **BranchWood**

   docs/design/linear-algebra/branchwood_persistent_matrix_inverse/paper.tex

   Blob 241d0c4ac9a9879bc7b0ddd64129b30b1e70af32.
   Supplies the midpoint-marking persistence proof, immutable microdifference
   factors, linked bordered LDU descriptors, update bound, and retained-space
   accounting. The new query uses these exact stored objects.

2. **RankLens**

   docs/design/linear-algebra/ranklens_research/paper.tex

   Blob 5d48d734b16cd62361fd1207cd1e4c367a08fe7d.
   Supplies the random sparse compression, nonsingular completion,
   nullspace-readout certificate, output-adaptive probability protocol, and
   the compact scalar-probe comparator. Its final section explicitly raises
   economical block queries as a way to reduce its quadratic readout cost.

3. **BranchRank**

   docs/design/linear-algebra/branchrank_research/paper.tex

   Blob 7e87ef20287b8f2eb78aff20864b22b502927ffa.
   Establishes the immediate cap-sensitive persistent-rank context.

The complete docs/design/README.md inventory was reviewed to identify
overlap with existing designs. The docs/theorems/README.md index,
docs/theorems/web/README.md, Anthropic fine-grained-algorithm statements,
OpenAI theoretical-CS family index, and Hexagon complexity catalog were
also screened. This was targeted research, not a claim to have checked the
proofs of every catalogued theorem.

## Durable7

https://github.com/VladimirReshetnikov/Durable7

The README describes immutable branching collections and explains why
amortized bounds must be checked under replay. Its retrieved README blob
was a8e25464f331843ffff78c4a2b03df86ef592d43.
PanelPatch uses those semantic lessons; it does not alter or integrate code
in Durable7.

## Closest external primary literature

### Dynamic inverse submatrices

Jan van den Brand, Danupon Nanongkai, and Thatchaphol Saranurak,
*Dynamic Matrix Inverse: Improved Algorithms and Matching Conditional Lower
Bounds*, FOCS 2019.

https://arxiv.org/abs/1905.05067

Theorem 4.3 and Lemma 4.9 already expose inverse submatrix queries and
rectangular product costs. The same ephemeral panel plateau can be derived
under the accepted arithmetic law. This precedent is why the paper does
not claim inverse-block queries themselves as new. Theorem C.11 also
studies explicit maintenance of a selected inverse block.

### An explicit modern panel/update tradeoff

Gramoz Goranci, Adam Karczmarz, Ali Momeni, and Nikos Parotsidis,
*Fully Dynamic Algorithms for Transitive Reduction*, ICALP 2025,
Theorem 6.2.

https://doi.org/10.4230/LIPIcs.ICALP.2025.92

It gives square inverse-panel queries in O(n^omega(delta,a,delta))
with update cost
O(n^(omega(1,a,1)-a) + n^(1+a) + |Y|).
The update profile and single-timeline setting differ from the compact
persistent profile analyzed here.

### Matrix-formula linearization

Jan van den Brand, *Unifying Matrix Data Structures: Simplifying and
Speeding up Iterative Algorithms*, SOSA 2021.

https://arxiv.org/abs/2010.13888

This framework reduces rational matrix expressions to inverse blocks.
The sandbox's block lift is within that established algebraic tradition;
its contribution is the explicit persistent scope and setup/update/space
contract.

### Fast elimination

James R. Bunch and John E. Hopcroft,
*Triangular factorization and inversion by fast matrix multiplication*,
Mathematics of Computation 28 (1974), 231–236.

https://doi.org/10.1090/S0025-5718-1974-0331751-8

Used for the standard relation between multiplication and elimination.

## Evidence boundaries

- The main inverse-panel and sandbox algebra is deterministic.
- RankLens's randomized projection/readout hypotheses remain unchanged.
  Raw completion panels stay internal.
- The numerical fast exponents count exact field operations and use the
  accepted full rectangular theorem.
- The executable uses classical prime-field kernels and checks algebra
  and persistent representation invariants.
- The source review supports a concrete improvement to the specified
  catalog design; it does not certify global publication priority.

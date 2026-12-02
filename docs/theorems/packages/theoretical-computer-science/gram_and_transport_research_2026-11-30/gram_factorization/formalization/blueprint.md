# Formalization blueprint: complete integral Gram recovery

This is a proof plan, not a compiled Lean formalization. The mathematical proof is in the accompanying paper.

## Minimal external interface

Use `QL.Minimal.RotationTheorem` from the pinned Anthropic source. It supplies one uniform program, a rank/input-size time bound, polynomially encoded outputs, and success at least 2/3 on positive instances. Do not assume behavior outside the promise.

Wrap the program with a timeout and an exact verifier for an integer U with determinant +/-1 and U^T Q U=I. Prove soundness of acceptance on every input and the positive-instance success bound. This is the only genuinely quantum step in the reduction.

## Algebraic interfaces and lemmas

1. `IntegralLattice`: free abelian finite rank; positive definite integer bilinear form.
2. `DualLattice`, `DiscriminantGroup`, and its Q/Z-valued bilinear form. Cardinality equals the Gram determinant.
3. `integralOverlatticeEquivIsotropicSubgroup`: include an explicit coordinate basis and distinguished inclusion of the input lattice.
4. `overlattice_det`: det(M)*[M:L]^2=det(L).
5. `finite_subgroup_small_generators`: an order-a subgroup has at most floor(log_2 a) generators; empty tuple when a=1.
6. `primitiveComplement`: for primitive P in unimodular U, K=P-perp intersect U is primitive and det(P)=det(K)=[U:P direct-sum K]. The proof extends integer functionals from P to U.
7. `lll_integral_gram_height`: rank c>=1 and determinant d give some Gram representative bounded entrywise by c*2^c*d. Use integral prefix determinants and the Lovasz Gram-Schmidt ratio.
8. `orthogonal_integer_automorphism`: an integer matrix S with S^T S=I is a signed permutation.
9. `canonicalRows_complete`: row sign normalization and lexicographic sorting classify exactly signed-row equivalence, including zero rows.
10. `restrict_standard_coordinates`: for integer U,R and integral Q, U^T Q U=I gives B=U^T Q R and B^T B=R^T Q R, assuming square full-rank U.

## Coverage proof

Given an actual rectangular factor, pull back its primitive saturation P. Enumerate this P via its discriminant subgroup. Choose a bounded Gram representative of the actual complement K. Transport the actual ambient standard lattice through that isometry; it becomes one of the enumerated gluings. Recognition returns an orthonormal basis, whose restriction differs from the original factor only by a signed permutation.

Do not require every enumerated P to remain primitive after gluing. Such candidates are sound and may duplicate other candidates; completeness uses the actual primitive closure.

## Computational layer

- Use exact integer HNF/SNF routines with polynomial bit bounds.
- Retain inclusion coordinates across every basis change.
- Enumerate at most 2^O(log^2 Delta) saturation/gluing tuples.
- Enumerate at most (2*c*2^c*d+1)^(c*(c+1)/2) complement matrices.
- Handle c=0 by the sole rank-zero complement of determinant one.
- Amplify per candidate using ceil(log_3(N/epsilon))+1 fresh executions.
- State no-false-output soundness separately from probabilistic completeness.
- Resource accounting follows the accepted source machine model; it is distinct from correctness of the integer certificate checker.

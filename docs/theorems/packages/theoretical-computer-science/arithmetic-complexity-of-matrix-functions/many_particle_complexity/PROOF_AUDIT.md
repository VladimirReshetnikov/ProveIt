# Proof audit (self-review)

## Core dependency chain

1. A fixed nonzero real group-algebra element acts nontrivially on every regular orbit of k distinct coordinate labels. It commutes with all identical-slot matrix actions. One active label and k−1 spectator labels yield orthogonal copies of a common spectator space. This does not assume the operator is a projection or self-adjoint.
2. Reshaping one tensor mode gives an n-by-n times n-by-(B n^(k−1)) product. Orbitwise coordinate conversion costs O(B n^k), including in mixed symmetry sectors. The upper exponent follows from imported R over R.
3. Third mixed derivatives on local open computation paths extract trilinear polynomial jets using the squarefree three-parameter algebra. A Taylor expansion through C^3 scalar gates gives O(s) multiplication gates; reverse differentiation and bilinear homogenization give O(s) rank, even allowing free linear maps.
4. Unit-norm constraints are respected via a local radial extension with O(D_n) additional smooth arithmetic. The lower proof does not assume a branch is valid at a special state. The joint batch normalization is essential for this simple extension; separate normalization of every batch member is not claimed.
5. Orthogonal derivatives are skew at the identity, so the same-state return derivative there is zero. A determinant-one sign flip on an even-sized active block gives a symmetric off-diagonal derivative and a factor −2, verified exactly by the checker.
6. For the two-point symmetric orbit, the tangent [K,A] produces a symmetric cross block (a−b)X, and spectator factors contribute a^(k−1). Relabel to a != 0. This factor can be arbitrarily small but is nonzero; border rank does not depend on its magnitude. No inverse is needed. Both multiplicities must be linear in n.
7. Jets are analytic in A, independent of base states. Continuation is applied to polynomials defining the complex rank closure, not to a branch of an algorithm or to exact rank itself. Each matrix promise is connected; the symmetric orbit can equivalently be handled by the connected SO(n) orbit parameterization. A nonempty relative open branch exists by continuity and bounded computation depth.
8. The finite-shape transfer is rank inequality (19) of the paper (label `eq:transfer`), independent of the numerical premise. Border rank dominates asymptotic rank by the polynomial-dimensional span of powers; block recursion and padding imply the asymptotic rank lower bound from imported R over C. Complexification only weakens real rank. For m=Theta(n), d=Theta(B n^(k−1)), the strict positive exponent gap absorbs the O(D_n) normalization and output-inner-product overheads.
9. Squaring does not hide the scalar on every open domain: its nonzero locus is dense by real-analyticity and a nonzero witness. A local smooth square root recovers the signed scalar at constant cost; no square root appears in the division-free upper algorithm.

## Edge cases and model limitations

- k and rho are fixed as n grows; k >= 2. Constants may depend on k, symmetry element, arity bound, multiplicity fraction and batch comparability constants, but not the domain radius or eigenvalue gap. All claims are asymptotic for sufficiently large n.
- A is supplied as a dense matrix, not an orthogonal generator, compressed description or eigenbasis. States are arbitrary dense real vectors in explicitly specified orbitwise orthonormal bases. No lower bound on a single matrix fixed in advance, Slater determinants, tensor-network descriptions, or a discrete promise with empty relative interior is asserted.
- Comparison paths have bounded depth, and scalar gates are C^3 on open domains of their evaluated arguments. Nonuniform real constants are permitted. We do not assert finite-precision or approximate hardness, nor a uniform algorithm generator, bit complexity, or endpoint O(n^E) time.
- This self-review and the finite checker are not independent refereeing or machine formalization. The upstream theorem is used exactly as requested, not independently verified. The novelty search was targeted, not exhaustive.

## Verification performed

`verify.py` exercises 7,321 exact integer/rational equalities, including symmetric, alternating, full and mixed permutation elements, orders 2 through 5, batches up to 3, both orthogonal witnesses, fixed spectra including zero and tiny gaps, projector idempotence and norm identity, direct versus mode contraction, squarefree reciprocal and return jets, and exponent arithmetic. It does not test the asymptotic exponent or construct the claimed fast backend. The manuscript compiled with pdfLaTeX twice without overfull-box or unresolved-reference warnings; all 10 pages were rendered and visually inspected as a contact sheet.

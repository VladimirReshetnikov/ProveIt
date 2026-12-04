# GaugeChain: independent theorem and proof notes

These are working mathematical notes, not a publication or a claim of global priority. The main design is a persistent AVL rope of matrix transitions with bounded-size, position-dependent, noncommuting gauge tags.

## 1. Exact problem and arithmetic model

Fix a commutative unital ring R, a matrix dimension m >= 2, and an integer r >= 0. A sequence consists of arbitrary matrices A_1,...,A_n in Mat_m(R). The A_i need not be invertible. Products are ordered from left to right. Each update returns an independent version; concatenation may use any two versions, including a version twice.

For a polynomial matrix H(t) with invertible values, define its action on an n-factor sequence by

    Gamma_H(A)_i = H(i-1)^(-1) A_i H(i),    1 <= i <= n.

When applied to a subrange, the local coordinate i starts again at 1. This is an application-time coordinate: later insertion or concatenation does not reinterpret an earlier update at the elements' new positions.

Count ring additions and multiplications, plus comparison/manipulation of O(log n)-bit sequence lengths, as unit operations. The coefficient bit complexity is not constant over Z or Q. A machine-word finite field/ring is the clean concrete unit-cost instantiation. No probabilistic arithmetic or hashing is needed.

## 2. Abstract boundary-action theorem

Let G be a group and M a monoid with commuting left and right G-actions such that multiplication satisfies the cancellation law

    (g^(-1) X h) (h^(-1) Y k) = g^(-1) (XY) k.

Matrices under multiplication are the main example. Let F be a family of functions h: Z -> G with finite representations, closed under pointwise multiplication, inversion, and integer translation Sh_a h(t)=h(t+a). Assume representation size at most S and all these operations, evaluation, and boundary action on M cost at most C. Let sequence summaries be (length, ordered product).

Then a persistent AVL rope supports:

* Build: O(n C) time and O(n S) space (a tighter build bound is available when tags are identities).
* Whole-sequence gauge: O(C) time and O(S) new storage.
* Gauge of a subrange, split, concatenation, insertion/deletion of one factor, and point replacement: O(C log(n+2)) time and O(S log(n+2)) new storage; concatenation uses the combined length in this expression.
* Point read and ordered product of a range: O(C log(n+2)) time; they can allocate no rope nodes.
* Length and whole product: O(1) handle/summary reads for fixed-size M; fork: O(1).

Proof obligations are elementary but must all be explicit: cancellation of internal boundaries; tag composition order; shift composition; immutable push; balancing only after tags have been distributed to the pieces being rearranged.

### Telescoping identity

The ordered product is

    [H(0)^(-1) A_1 H(1)] [H(1)^(-1) A_2 H(2)] ...
    [H(n-1)^(-1) A_n H(n)]
      = H(0)^(-1) (A_1 ... A_n) H(n).

Only adjacent H(j) H(j)^(-1) cancel. Neither commutativity nor invertibility of any A_i is used.

### Concatenation restriction

For sequences X,Y with |X|=a,

    Gamma_H(X || Y) = Gamma_H(X) || Gamma_(Sh_a H)(Y).

Consequently

    H(0)^(-1) P_X P_Y H(a+b)
      = [H(0)^(-1) P_X H(a)] [H(a)^(-1) P_Y H(a+b)].

The right-child shift is essential. Treating this as an ordinary same-tag monoid action is false.

### Composition order

Apply F first and H second:

    H(i-1)^(-1) [F(i-1)^(-1) A_i F(i)] H(i)
      = (F(i-1) H(i-1))^(-1) A_i (F(i) H(i)).

Thus Gamma_H after Gamma_F equals Gamma_(F H). If the stored tag is F, a new action H changes it to F H, not H F. This is a right action under the conventional operation order. Pointwise multiplication is generally noncommutative.

### A concrete failure of same-tag distributivity

In UT_3(R), over R=Z for example, let

    H(t) = I + t E_12 + t E_23,

whose inverse also has an E_13 term t^2. Take X=Y=(I), one identity factor each. Gauging the two-factor concatenation gives total H(2). Applying the same unshifted tag separately gives H(1)^2 = I + 2 E_12 + 2 E_23 + E_13, which differs from H(2). Therefore even identity data show that the ordinary APFT same-tag homomorphism law does not apply. With the shifted right tag, the two products are H(1) and H(1)^(-1)H(2), which multiply to H(2).

## 3. A finite tag group stable under arbitrarily long histories

Define U_(m,r)(R) to consist of upper unitriangular polynomial matrices H(t) with

    H_ii(t)=1;  H_ij(t)=0 for i>j;
    deg H_ij <= r(j-i) for i<j.

Every off-diagonal polynomial is stored densely, including zero coefficients, to give a representation with an explicit upper bound independent of history. Its number of scalar coefficients is

    D = sum_(g=1)^(m-1) (m-g)(r g+1)
      = r m(m^2-1)/6 + m(m-1)/2.

The case r=0 is an ordinary constant upper-unitriangular gauge group. The position-dependent new case is r>=1.

### Closure under product

For i<j,

    (HK)_ij = H_ij + K_ij + sum_(i<k<j) H_ik K_kj.

Each summand has degree at most r(k-i)+r(j-k)=r(j-i). Diagonal and lower-triangular constraints are preserved. Matrix associativity gives an associative tag law.

### Closure under inverse

Let K=H^(-1). Compute by increasing gap j-i:

    K_ii=1;
    K_ij = -H_ij - sum_(i<k<j) H_ik K_kj.

Previously computed terms obey their weighted degree bounds, so the same degree sum proves deg K_ij<=r(j-i). This gives HK=I; an upper triangular matrix with unit diagonal has a unique two-sided inverse over a unital ring. Equivalently, if H=I+N, then H^(-1)=I-N+N^2-...+(-N)^(m-1), since N^m=0. This proof does not divide coefficients and remains valid in small characteristic and rings with zero divisors.

### Closure under translation

For q(t)=sum_(j=0)^d c_j t^j,

    q(t+a)=sum_(i=0)^d [sum_(j=i)^d c_j binom(j,i) a^(j-i)] t^i.

The degree never increases. The binomial coefficients are integers interpreted in R; no factorial inverses are required. Translation is an automorphism of the tag group: Sh_a(HK)=(Sh_a H)(Sh_a K), Sh_a(H^(-1))=(Sh_a H)^(-1), and Sh_a Sh_b=Sh_(a+b).

### Explicit parameter costs

With ordinary dense polynomial arithmetic, the scalar operation costs are:

* Evaluation of all tag entries at one point: O(D+m^2).
* Translation: O(r^2 m^4 + r m^3 + m^2).
* Tag multiplication and the triangular inverse recurrence: O(r^2 m^5 + r m^4 + m^3).
* An m-by-m dense summary product, or action by two evaluated boundary matrices: O(m^3).

Thus C=O(r^2 m^5+r m^4+m^3) is a simple uniform per-node bound, with node storage O(D+m^2). These are conservative classical-arithmetic bounds, not claimed optimal. More precise cost formula for tag multiplication is the sum over a,b>=1 with a+b<m of (m-a-b)(r a+1)(r b+1), plus O(D). The leading term has order r^2 m^5. The shift cost sums (m-g)(r g+1)^2. Fixed m and r give O(1) tag work.

When exposing a whole product as an actual m-by-m value rather than a borrowed immutable summary handle, charge its m^2 output size. Similarly reading an input tag takes Omega(D) time when parameters vary.

## 4. The seven-coefficient noncommuting instance

For m=3,r=1, write

    H(t) = [[1, a(t), b(t)], [0,1,c(t)], [0,0,1]],

where a and c are affine, and b is quadratic. Exactly seven coefficients suffice. For triples (a,b,c) and (alpha,beta,gamma),

    (a,b,c)*(alpha,beta,gamma)
      = (a+alpha, b+beta+a*gamma, c+gamma),
    (a,b,c)^(-1) = (-a, a*c-b, -c).

The affine-affine product is quadratic, so every formula stays in the same seven-dimensional coefficient space. A sequence of arbitrarily many updates never grows the tag representation. For H=I+a(t)E_12 and K=I+c(t)E_23, HK has an E_13 term a(t)c(t), while KH does not. This makes noncommutativity visible with only three states.

The quadratic central slot is necessary for closure: restricting every off-diagonal entry to degree at most one fails on (I+t E_12)(I+t E_23), whose E_13 entry is t^2. This counterexample explains the weighted-degree rule rather than treating it as an arbitrary restriction.

## 5. Persistent AVL representation and proof invariants

An internal node stores immutable children L,R, its length ell=|L|+|R|, AVL height, an effective ordered product P, and pending tag F. Its semantics is

    Gamma_F(sem(L) || sem(R)).

Its cached effective product therefore equals F(0)^(-1)(P_L P_R)F(ell). At a leaf, keep the actual effective matrix and no pending tag, or use the same rule with length one. Empty nodes have product I and no tag; any action on the empty sequence is a no-op.

Applying H to an internal node creates a new node with identical children/shape, cached product H(0)^(-1) P H(ell), and pending tag F H. The old node is untouched. Applying H to a leaf directly transforms its matrix at coordinates 0 and 1.

Pushing F creates child views L'=apply(L,F) and R'=apply(R,Sh_|L| F), and resets the exposed parent's tag to identity. It is incorrect to reuse F unchanged on the right child. It is also incorrect to rotate child pointers under an unpushed tag: a tag's local coordinate origin belongs to the original subtree. Expose/push the nodes involved in a rotation, rearrange effective child views, and recompute products from those views.

Standard AVL joins walk only a height difference and perform O(1) rebalancing at each visited level. Splitting uses the usual height-aware join reconstruction, whose costs telescope to O(log n); repeatedly joining by a non-height-sensitive helper can accidentally introduce a second logarithm and must be avoided. Every visited node incurs O(C) work. All cloned nodes have bounded tag size, so arbitrary branching does not reintroduce a history parameter. No amortized argument is needed.

Read-only queries carry accumulated tags to child calls. At a node with stored F and outer accumulated H, the effective tag on raw children is F H, with the right restriction shifted by the raw left length. A fully covered node applies only the outer H to its already-effective product; applying stored F again would double-count it. The implementation can instead use immutable apply/push views for simplicity; that preserves time but allocates O(log n) temporary nodes. Do not advertise zero node allocations unless implemented and checked.

For concat(X,X), the two references share the old root. Future lazy tags attach to copied handles, never mutate that root. A point assignment overrides exactly one current effective matrix after pushing surrounding tags; it must not reinterpret the newly assigned matrix through earlier updates. This is easiest by replacing an exposed leaf with a fresh leaf.

## 6. Comparison to actual nearby structures

Durable7's measured finger trees cache arbitrary monoid products but their ordinary interface does not support the position-dependent endpoint action. Eagerly changing k factors costs Omega(k) writes; replaying k point replacements costs O(k log n); splitting a range and rebuilding it can attain O(k+log n), which is the fair eager comparator. GaugeChain reduces this particular operation to O(log n), and a whole-chain action to O(1), for fixed tag parameters. This is an operation-specific separation from eager representations, not a lower bound against all existing or imaginable data structures.

APFT's algebra requires uniform element-wise action and same-tag distributivity. Its paper's limitation paragraph explicitly leaves positional arithmetic progressions as future work. GaugeChain uses a shifted right action and boundary cancellation instead. Its algebra could be incorporated into an appropriately generalized finger-tree backend; the AVL shape itself is not the new contribution.

FrameDeque already handles constant matrix multipliers plus polynomial vector offsets and exact additive moments; its paper expressly excludes arbitrary position-dependent multipliers A(i) because repeated composition raises their degree. GaugeChain's weighted-degree triangular family supplies one structured noncommuting exception to that obstacle. The main summary here is a noncommutative product, not an additive moment. FrameDeque's catenation bound is better than the deliberately simple worst-case AVL implementation, so do not claim to dominate FrameDeque globally.

## 7. Applications and boundaries

### Time-dependent coordinates for linear dynamics

Use row states x_i=x_(i-1)A_i. Define x_i'=x_i H(i). Then

    x_i' = x_(i-1)' [H(i-1)^(-1) A_i H(i)].

The gauge action therefore applies a compact position-dependent change of coordinates to every transition in a model. It supports singular transitions. Boundary-conditioned evolution x_a P[a:b] and scalar contractions u P v can be read from range products, with boundary vectors transformed consistently if the intended physical trajectory is to remain unchanged. Applying the matrix update while leaving boundary data fixed changes that contraction and is a legitimate counterfactual edit; the API must distinguish those meanings in examples.

### Scalar affine recurrences and polynomial drift

Let y_i=a_i y_(i-1)+b_i and row state (1,y_i). Then

    A_i = [[1,b_i],[0,a_i]].

For H(t)=[[1,p(t)],[0,1]], the new coordinate is y_i'=y_i+p(i), and

    A_i' = [[1, b_i+p(i)-a_i p(i-1)], [0,a_i]].

Thus a degree-r polynomial drift can be applied to the state trajectory by changing all intercepts according to b_i'=b_i+p(i)-a_i p(i-1) in logarithmic range time, even when a_i=0. The gains a_i may vary arbitrarily with i. A naively cached sum of b_i is insufficient to update the product; the boundary product identity is what makes the operation cheap. This is a concrete, easily checked use case for time series recurrences, chained affine maps, and scenario versions.

### Matrix-product / transfer-network gauge changes

Bond-gauge cancellation is standard in matrix product states and transfer matrices. GaugeChain stores many editable historical gauges compactly when the allowed gauge field is in the stated polynomial triangular family. It does not implement arbitrary tensor-network contractions, arbitrary GL_m-valued functions, or arbitrary polynomial matrix fields. Numerical stability of repeated real-valued gauge changes is separate from exact ring-operation complexity.

### Ordinary reversal is unsupported

Reversing the order of factors does not preserve telescoping: backward products introduce unrelated H(j)H(k)^(-1) between factors. Storing both forward and backward products does not solve this in constant size, since a gauge does not update the backward product by a boundary formula. Do not silently inherit an ordinary reverse operation from an acted rope.

Optional valid variant: over a commutative ring define A^dagger=J A^T J for the anti-diagonal permutation matrix J. Reverse the sequence and apply dagger to every factor. Its summary is P^dagger, and the transformed tag is H_tilde(t)=(H(n-t)^dagger)^(-1). This remains upper unitriangular and obeys the same weighted degree. The identity follows by applying the anti-automorphism to H(j-1)^(-1)A_jH(j). The implementation need not include this optional extension.

## 8. An optional graded-vector corollary

This is a possible future extension, not required for GaugeChain. Let H(t) be any upper triangular polynomial matrix with constant diagonal and deg H_ab<=r(b-a); diagonal entries need not be units. The family is a monoid, even with singular members. For column-valued records x_i in R^m, support x_i' = H(i)x_i.

Cache graded moments M_(a,j)=sum_i i^j x_(i,a) for 0<=j<=k+r(a-1). A transformed moment for row a needs moments of component b>=a up to degree j+r(b-a), at most k+r(b-1), so this summary family is closed. Its number of scalars is m(k+1)+r m(m-1)/2. Translation of coordinates preserves degrees. This supplies structured position-dependent multiplicative mixing absent from FrameDeque's constant-multiplier family; it may deserve a separate paper, but should not distract from the current precise product problem.

## 9. Optional entry-moment augmentation of GaugeChain itself

This strengthens the core product representation without changing its tag family. Fix K>=0 and let factor indices be i=1,...,n. For each entry (a,b), store

    M_(a,b,j) = sum_(i=1)^n i^j (A_i)_(a,b),
    0 <= j <= E_(a,b) = K+r(m-1+a-b).

All E_(a,b) are nonnegative. The smallest bound is K for (a,b)=(1,m); the largest is K+2r(m-1) for (m,1). The number of moments is exactly

    S = sum_(a,b) [E_(a,b)+1]
      = m^2 [K+1+r(m-1)],

because sum_(a,b)(a-b)=0. Thus the summary stores the ordered product and finitely many additive entrywise moments simultaneously.

### Closure under gauge actions

Write L(t)=H(t-1)^(-1) and R(t)=H(t). Then

    (A_i')_(a,b) = sum_(u>=a, v<=b) L_(a,u)(i) (A_i)_(u,v) R_(v,b)(i).

The scalar coefficient polynomial multiplying source entry (u,v) has degree at most

    r(u-a)+r(b-v) = r[(u-v)-(a-b)].

Therefore every target moment of order j<=E_(a,b) needs only source moments up to

    j+r[(u-v)-(a-b)] <= K+r(m-1+u-v) = E_(u,v).

This proves exact closure. Translation by -1 in the left factor preserves the degree bounds and uses integer binomial coefficients, so the proof remains valid over any characteristic. The ring is commutative in these notes, allowing the two scalar polynomial coefficients to be multiplied around A_(u,v); however the staged formulas below also work over a noncommutative ring with central integer coordinates if coefficient ordering is retained.

If q_(a,b,u,v)(t)=L_(a,u)(t)R_(v,b)(t), then the explicit direct formula is

    M'_(a,b,j) = sum_(u>=a,v<=b) sum_d q_(a,b,u,v,d) M_(u,v,j+d).

For computation, use two triangular stages rather than constructing all m^4 coefficient polynomials:

    B_(a,b,j) = sum_(u>=a) sum_d L_(a,u,d) M_(u,b,j+d),
    M'_(a,b,j) = sum_(v<=b) sum_d B_(a,v,j+d) R_(v,b,d).

The same graded degree bounds hold separately for each stage. Write

    E = K+2r(m-1)+1,   R0=r(m-1)+1.

Each stage costs O(m^3 E R0) scalar operations by naive convolution. The inverse/translation of the polynomial tag can be charged to C_tag as above. Compute all output moments into fresh storage; an in-place overwrite would mix old and new values.

### Concatenation and range-local coordinates

For X of length a and Y in its own local coordinates 1,...,|Y|,

    M^(X||Y)_(u,v,j)
      = M^X_(u,v,j)
        + sum_(d=0)^j binom(j,d) a^(j-d) M^Y_(u,v,d).

Every moment degree remains within its own coordinate's envelope. The total shift/merge cost is O(m^2 E^2), plus O(m^3) for the ordered product. Powers and binomial coefficients can be generated without division. A subrange query can return moments in the subrange's own coordinates by accumulating the returned canonical pieces with this merge law. Coordinate conversion to global query indices is one additional binomial shift.

### Augmented theorem

With fixed m,r,K, the same O(1) global gauge and O(log n) worst-case local operations hold while supporting all stored entrywise moments in addition to the matrix product. Per copied node, storage is O(D+m^2+S). A conservative variable-parameter node cost is

    C_aug = C_tag + O(m^3 E R0 + m^2 E^2).

Initial construction is O(n[m^3+m^2 E^2]) arithmetic operations; initialized leaf moments all equal the corresponding leaf entry since i=1. Summary reads have the ordinary output-size cost if the caller asks to copy all S moments, rather than access one cached scalar.

This augmentation is useful when an application needs both composed dynamics and cumulative transition statistics, polynomially weighted calibration sums, or aggregate matrix entries. It should be identified as a proved optional augmentation if the reference implementation stores only products. It is not necessary to implement every corollary to validate the core prototype, but the main abstract must not imply implemented coverage.

## 10. Bibliographic notes and novelty statement

* Ralf Hinze and Ross Paterson, "Finger trees: a simple general-purpose data structure," Journal of Functional Programming 16(2), 197-217 (2006). Original author PDF: https://www.cs.ox.ac.uk/ralf.hinze/publications/FingerTrees.pdf . Establishes persistent measured sequences and monoid summaries.
* James R. Driscoll, Neil Sarnak, Daniel D. Sleator, Robert E. Tarjan, "Making data structures persistent," Journal of Computer and System Sciences 38(1), 86-124 (1989). Author-hosted PDF: https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf . Classical persistence background.
* Ulrich Schollwoeck, "DMRG: Ground States, Time Evolution, and Spectral Functions," lecture notes, Correlated Electrons: From Models to Materials (2013), section 16.1 / Eq. (8). https://www.cond-mat.de/events/correl13/manuscripts/schollwoeck.pdf . Explicit MPS gauge pair M_i -> M_i X, M_(i+1) -> X^(-1) M_(i+1).
* Ulrich Schollwoeck, "The density-matrix renormalization group in the age of matrix product states," Annals of Physics 326(1), 96-192 (2011), arXiv:1008.3477. https://arxiv.org/abs/1008.3477 . Suitable canonical reference for standard bond-gauge cancellation; verify exact section if cited for a particular formula.
* Antti Laaksonen, Competitive Programmer's Handbook, 2018, polynomial updates section. Original PDF commonly at https://cses.fi/book/book.pdf ; targeted search found the polynomial-shift formulas in a Rust edition at https://book.micheletti.io/lazy_propagation.html . Prefer the original source when retrieving for citation. Polynomial lazy propagation and coordinate shifts are established.
* APFT source inspected directly via GitHub: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/catenable-sequences/acted_persistent_finger_tree/paper/apft_paper.tex . Its definition imposes uniform element-wise actions and the same-tag homomorphism rule; its final limitations section proposes position-dependent actions as future work.
* FrameDeque source inspected directly via GitHub: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/catenable-sequences/FrameDeque_research/paper/pcd_paper.tex . It supports x_i -> A x_i+p(i) and moments, and explicitly excludes arbitrary position-dependent A(i) because degrees grow under composition.
* Durable7: https://github.com/VladimirReshetnikov/Durable7 ; design catalog: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design . Repository facts should be pinned to the versions actually read by the main researcher.

Suggested status sentence: "We propose and analyze a persistent matrix-chain representation combining boundary cancellation with a bounded-degree noncommuting polynomial tag family. The individual ideas of gauge cancellation, lazy propagation, and persistent balanced trees are established; the claimed contribution is this explicit operation family, its closure proof, and its branching-safe implementation. We establish a separation from eager factorwise updates, not a universal optimality or priority claim."

Targeted searches for data structures combining polynomial gauge transformations, matrix products, persistent ropes, and segment trees found no matching implementation or theorem. A finite search cannot establish novelty. Avoid the name GaugeRope: a separate November 2026 transformer paper already uses GaugeRoPE.

## 11. Independent audit risks

1. The representation bound is independent of update count only because degrees are graded by matrix superdiagonal. Uniform degree bounds fail.
2. Composition is old times new. A noncommutative test is mandatory.
3. The right child gets a shifted tag; rotations must push before moving pieces.
4. Queries must not apply a node's own pending tag twice to its effective summary.
5. The O(log n) split proof requires a correct height-aware AVL join, and tests should check heights, products, immutable historical branches, and exact leaf contents after splits and concat.
6. Ordinary reversal is outside the core theorem.
7. Bounds are ring-operation bounds. Python arbitrary integers can grow and should not be benchmarked as a word-RAM implementation without explicit finite-ring arithmetic.
8. Eager comparison should use O(k+log n) rebuilding, not only the avoidably slow O(k log n) k-point method.
9. No theorem says all position-dependent invertible polynomial matrices admit compact tags. The restricted group is central to the result.
10. Reclaiming unreachable nodes, thread-safe allocation, and Durable7's nine-language parity are engineering follow-ups, not claims of this prototype.

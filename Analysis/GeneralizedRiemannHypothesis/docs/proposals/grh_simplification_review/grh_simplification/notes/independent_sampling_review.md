# Independent review of the finite-sampling proposal

Source commit: `9f4baafefb9e7b63eddc520f55747daf0ed20623`.
Primary source: `src/Lib/Shimura/ThetaNormality/NormalGeneration.lean`.

## Verdict

The mathematical replacement is valid. The frame identity forces every nonarchimedean homogeneous seminorm contracted by the frame operators to be proportional to a finite sample norm. A maximal-determinant selection of sample rows then gives an exact Gauss basis. Neither completeness, spherical completeness, a discrete value group, nor a preexisting integral lattice is needed.

The source adapters described below are real obligations, not automatic consequences of the generic Lean checks. The useful source-level consequence is an explicit free basis for each ball whose radius is the norm of an actual nonzero vector. A net source-line saving has not been demonstrated. In particular, the weighted orbit-lattice theorem must remain for `ArcExtension.lean:335`.

## 1. Frame identity, with the weaker contraction hypothesis

Let K be a field with multiplicative valuation v, let U be a K-vector space, and let nu satisfy nu(0)=0, nu(x+y)<=max(nu(x),nu(y)), and nu(ax)=v(a)nu(x). Suppose a finite nonempty family of linear maps A_i,B_i and a linear functional ell obey

    ell(x) y = sum_i ell(A_i y) B_i x,
    nu(A_i x) <= nu(x),   nu(B_i x) <= nu(x).

Set M(x)=max_i v(ell(A_i x)). Choose j attaining M(x), apply the displayed reconstruction with x replaced by A_j x, and apply nu. Each summand has norm at most M(y)nu(x). Thus

    M(x)nu(y) <= M(y)nu(x).

Interchanging x and y proves equality. Exact isometries are sufficient but unnecessary. This argument is valid even before assuming nu definite. Definiteness is used later to divide by positive norms.

For the theta representation, source `sum_shift_mul_shift` gives

    d sum_h ell(U_{-a_h} y) U_{a_h} x = |H| ell(x) y,

where H is the finite dual-lattice quotient, d is its associated theta dimension, and a_h are representatives. Use

    A_h=U_{-a_h},   B_h=(d/|H|)U_{a_h}.

The private cardinal-unit lemma at lines 131–142 already shows |H| is a valuation unit when a unit integer kills H. Every natural number d satisfies v(d)<=1. Therefore B_h is a contraction. This avoids needing a separate argument that |H|=d^2 implies v(d)=1. The alternative B_h=d^{-1}U_{a_h} is mathematically correct, but then the dimension-unit argument must actually be provided.

Projective theta phases introduce no gap: the source orthogonality theorem already accounts for them, and `IsAmpleType.thetaNorm_thetaShift` at lines 291–299 is the exact norm-invariance statement. The latter uses that the relevant shifts are torsion and hence their phase factors have valuation one. Arbitrary unweighted or weighted shift formulas cannot be substituted without this check.

## 2. Two source adapters that cannot be omitted

**Nonzero evaluation functional.** Evaluation at zero need not be nonzero on an arbitrary theta space: a one-dimensional odd theta system is a familiar obstruction. For generic sampling and normal-ball results, choose z with f(z)!=0 for the given nonzero reference section f, and take ell=eval_z. The frame then proves that the finite sample map is injective. Indeed, if every sample of y vanishes, choose x with ell(x)!=0 in the reconstruction and obtain y=0.

**The enlarged lattice.** `exists_smul_thetaNorm_eq` permits L subset L0, f in both theta spaces, and g initially only in the theta space for (L0,B,zeta). Its norm is still the ambient norm for L. Before applying the ultrametric norm lemma to the whole smaller theta space, prove it lies in the ambient theta space. The shortest argument is another use of the frame: ell(f)g is a finite linear combination of the dual-L0 shifts of f; all these shifts lie in the ambient dual-L lattice and preserve the ambient theta space. Since ell(f)!=0, g lies there too. This also supplies the boundedness hypotheses needed to manipulate the NNReal supremum defining thetaNorm.

**Membership in an arbitrary module containing the orbit.** The module M in `exists_smul_thetaNorm_eq` is only assumed to contain all shifts of f; it is not assumed shift-stable. For g!=0 choose q=ell(A_j f) and r=ell(A_k g) attaining the two finite sample maxima. Apply the frame to (A_j f,g) and divide by r:

    (q/r)g = sum_i (ell(A_i g)/r) B_i A_j f.

Each coefficient lies in O. Each B_i A_j f is an integral scalar times a unit phase times one allowed shift of f, hence lies in M. Taking y=(q/r)g and c=r/q gives the required factorization, while the cross identity gives nu(g)=v(c)nu(f). The zero-g case is separate and immediate. This replaces the old intersection-of-all-shift-preimages construction, but still requires the unit-phase composition adapter.

## 3. Maximum minors, without a topological hypothesis

Let E:U->K^A be the injective finite sample map, and choose any finite basis of U. Select d sample rows whose d-by-d determinant has largest valuation among all ordered row selections; at least one determinant is nonzero. The selected rows form a dual basis. Write z_j for its primal dual basis.

Cramer's rule, replacing the j-th selected row by any other sample row, gives

    det(selected rows) ell_a(z_j) = det(replaced rows).

The maximality of the selected determinant yields v(ell_a(z_j))<=1. Repeated rows are harmless: their determinant is zero. The selected rows satisfy ell_{S(j)}(z_k)=delta_{jk}. Consequently

    M(sum_j c_j z_j) = max_j v(c_j).

Everything here is finite. No supremum over an infinite value set is asserted to be attained.

## 4. Only attained radii are normalized

For the reference f!=0, M(f)>0, and M(f)=v(q) for one of the finitely many nonzero samples q. Set e_j=q z_j. The cross identity proves

    nu(sum_j c_j e_j) = nu(f) max_j v(c_j).

Thus the closed ball of radius nu(f) is the direct sum of O e_j; its strict ball is the direct sum of m e_j, where O={v<=1} and m={v<1}. The strict statement uses finiteness: a finite maximum is below one precisely when each entry is below one. The assertion does not need a scalar with v(q)=nu(f), which need not exist; q is chosen to match M(f), and the proportionality constant cancels.

Do not strengthen this to arbitrary real radii. In a nondiscrete value group, a general radius need not be in the value group, and its associated ideal need not be principal. The source only asks for radii nu(f), so the attained-radius statement is exactly sufficient.

The source `finrank_reduction_eq` then has a direct coordinate proof: lift each e_j through ballMap, reduce these lifts, prove spanning by subtracting their coordinate combination, and prove independence by lifting coefficients through the surjective O->k map. A zero reduction has all coefficients in m by the strict-ball description. No flat-to-free theorem or finite-generation assumption on W is mathematically necessary for this replacement.

## 5. Primitive row normalization in the strict-coordinate theorem

`thetaNorm_lt_iff_coords` has a point family which covers the dual lattice modulo L, but it does **not** require every additional point in the family to belong to the dual lattice. This distinction matters.

Choose b0 covering zero, so pt(b0) lies in L. The primitive integral normalization supplied by `h_scaled` makes ell(x)=x(pt(b0))/s(b0) integral on the reference ball and equal to a unit on some element of it. Each shifted row ell composed with A_h is again integral and primitive, since the shift and its inverse preserve the ball. Quasi-periodicity relates this shifted row to the normalized evaluation at a chosen point covering pt(b0)-a_h. Both proportional rows are integral and primitive on the ball; evaluating at a unit witness for each shows that their proportionality scalar has valuation one.

All finite sample rows are therefore bounded by one on the ball, and one has a unit witness. The cross identity forces M(f)=1, hence M(x)=nu(x)/nu(f). The hypothesis that every supplied normalized coordinate is strictly below one implies all finitely selected sample rows are strictly below one, proving the converse direction.

The forward direction must also handle extra points outside the dual lattice. Use the Gauss basis (or radial factorization) to write x=gamma*y with y in the ball and v(gamma)<1. Every supplied normalized row is integral on y, so its value on x is strictly below one.

The existing quasi-periodicity and row-comparison argument at lines 679–702 remains needed in substance. It should not be credited as a deletion with no replacement cost.

## 6. Exact accounting and retained dependencies

The following counts use the pinned source and include the line ending `:= by` in each proof. Full-line `--` comments and blank lines are omitted only in the last column.

| Target theorem | Complete theorem lines | Proof lines | Physical proof lines | Nonblank, noncomment proof lines |
|---|---:|---:|---:|---:|
| exists_smul_thetaNorm_eq | 360–411 | 366–411 | 46 | 37 |
| mem_of_mem_normBall | 417–432 | 421–432 | 12 | 11 |
| finrank_reduction_eq | 569–635 | 575–635 | 61 | 50 |
| thetaNorm_lt_iff_coords | 644–709 | 647–709 | 63 | 53 |
| Total | 201 physical theorem lines | | 182 | 151 |

These are gross target sizes, not expected deletions. The new reusable frame and maximum-minor lemmas, the theta adapters, and the primitive-row normalization must all be charged against them. The original weighted theorem at lines 147–229 remains because `ArcExtension.lean` uses arbitrary reciprocal weights and a universal statement about stable O-submodules, not a given invariant norm. Neither the finite norm theorem nor the existence of a Gauss basis supplies that stronger interface.

The honest claim is a mathematically shorter and more explicit route for this consumer, with a verified generic core and an integration plan. A measured net Lean line reduction is not established.

## 7. Independent finite example review

The root's exact-rational script `checks/check_finite_sampling.py` uses the four Pauli/Weyl operators on Q^2, ell(x)=x_1, and nu(x)=max(|x_1+x_2|_p,|x_1-x_2|_p). Its reconstruction coefficient is 1/2. The reconstruction identity is correct. The norm is invariant under both coordinate exchange and sign change for every p. For odd p it agrees with the coordinate maximum. At p=2, with x=(1,0), y=(1,1), the claimed cross identity has sides 1/2 and 1, correctly demonstrating failure when B_h=(1/2)U_h is not contractive. This is an exact diagnostic example, not evidence that replaces the general proof.

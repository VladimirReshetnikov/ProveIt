# Principal additional simplification: construct the neighbour lattice, not a unitary carrying it

## Scope and freshness

The initial analysis used ProveIt commit `065d677592940df3a48762d427d3efa6bd3acdef`; the final source and proposal audit is pinned to `5719b1e3620ac993a600a9fcd8ae28e6e6ace986`. The principal target files are byte-identical between these revisions. The new proposal `Dirichlet_GRH_Weil_simplifications` is an exclusion: its `sections/fixed.tex` and `ports/neighbour_witness.patch` already use the supplied neighbour unitary instead of constructing an arbitrary second unitary. That proposal explicitly retains `latticeUnitary` and the integral matrix `B = i g + k c`.

The additional step here removes the **supplied neighbour unitary itself**. Define its lattice directly by one primitive residue congruence and its dual residue line. Use an integral section `C = i + k a` and its adjoint. Do not construct `neighbourAxis`, `neighbourScale`, `neighbourMatrix`, `neighbourCoeff`, `neighbourUnitary`, or `latticeUnitary`.

The earlier residue-projector gluing proposal acts on a different part of the source and retains a unitary-realization step. The proposal auditor has checked that the present mechanism is additional to both that proposal and the new supplied-unitary shortcut. The primitive hyperplane/dual-line identity, character orthogonality, and fixed-line arguments are classical/shared ingredients, not claims of mathematical novelty.

## The direct lattice

Let `e` and `t` be `PairIndex.lastSource` and `PairIndex.lastTarget`. Write `eta` for `normNegOne`; thus eta is an integral unit and

    eta * bar(eta) = -1.

Let P be the split level above the prime N, let S=P union bar(P), and let pi be the source's split-squarefree idele, so pi*bar(pi)=N, pi is a uniformizer on P and a unit elsewhere. The scalar kappa_j has norm one in each row and equals one on S.

First define an unscaled O-module M0 by the following **global** conditions on a vector x:

    x_j is integral for j different from e,t;
    bar(pi) x_e and bar(pi) x_t are integral;
    pi^(-1) (bar(eta) x_e - x_t) is integral.                 (A)

Define M=diag(kappa) M0, and apply this column by column for the Hom-space indexed by X'. There is no group-valued unitary witness in the definition.

The equivalent local description is:

| Place | M0 |
|---|---|
| w in P | integral vectors with x_e + eta x_t in pi O_w |
| w in bar(P) | O_w^R + bar(pi)^(-1) O_w (eta e - t) |
| w outside S | O_w^R |

At P, bar(pi) is a unit and `bar(eta) x_e - x_t = bar(eta)(x_e+eta x_t)`. At bar(P), pi is a unit and the pole direction satisfies `bar(eta)*(eta)-(-1)=0`. Outside S, both pi and bar(pi) are units. This proves the equivalence, including signs.

An alternative global presentation useful for compactness and representatives is M0=H+D, where H is the subgroup of the standard lattice satisfying the P-side row congruence, and D is the image of the compact module O under

    a |-> 1_bar(P) N^(-1) (eta e-t) a.

The group H is compact open; D is compact. Thus M0 is compact open and O-stable. Multiplication by diag(kappa), with inverse diag(bar(kappa)), preserves these properties. Alternatively, compactness and openness follow directly from the bounded denominators and congruences in (A).

### Self-duality, with a two-coordinate proof

For a primitive row rho=(1,a), the local lattice

    H={x in O^r : rho x in pi O}

has basis `pi e`, `t-a e`, and the remaining coordinate vectors. A vector y in the conjugate local space annihilates H precisely when

    bar(pi) y_e is integral,
    y_t-bar(a)y_e is integral,
    y_j is integral for all remaining j.

Consequently its annihilator is

    O^r + bar(pi)^(-1) O (e+bar(a)t).

For a=eta this is `O^r+bar(pi)^(-1)O(eta e-t)`, since eta is a unit and eta*bar(eta)=-1. Thus the P-side and bar(P)-side lattices in the table are exact mutual annihilators. The other places are standard, and diag(kappa) preserves the Hermitian pairing. Therefore M is self-dual for the source's character `selfDualAddChar`.

This argument uses a primitive row whose first coefficient is one. It requires neither a general Pontryagin-duality theorem nor a new finite symplectic quotient, and works without division by two.

### The existing residue representatives become immediate

The source's `neighbourTranslation y` is exactly

    (eta e-t) * star(residueOverN y),

column by column. It is supported at bar(P) and gives all classes of the pole line modulo integral vectors. The coefficient at t is -1, a unit, so the residue class is unique. At P the lattice is contained in the standard lattice, so it contributes no nonintegral coset. Away from S, the lattice is simply diag(kappa) times the standard lattice.

Accordingly the source's unchanged quotient and representative interface is

    M/(M intersect L0) = (X' -> P -> ZMod N) times AwayLatticeQuotient,
    representative(y,q) = neighbourTranslation(y) + representative(q).

This replaces proving residue completeness by applying and undoing the rank-one neighbour matrix. It also preserves the cardinality and denominator of every subsequent sum.

## The section theorem that replaces B=i g+k c

Let i:W0->W and k:J->W be the embedding and isotropic frame of a source splitting. The source gives

    i* i=1,   i* k=0,   k* i=0,   k* k=0.

Let L be the input standard lattice, and let M be any compact open O-stable self-dual lattice of W0. Suppose a:J-valued linear map is supplied such that

    C=i+k a,
    C(M) subset L.                                           (B)

Then

    C* i=1,   C* k=0,   C* C=1,   C*(L) subset M.             (C)

Only the last assertion needs explanation. If l lies in L and m in M, then

    <m,C*l> = <Cm,l>

is integral, since Cm and l lie in L. Self-duality of M gives C*l in M. Thus the adjoint control needed in the current proof follows from integral-section duality, not from a square unitary g and an integral basis matrix B.

Let T denote the exact finite Heisenberg operator. Let Z be the existing `zeroTermFin`, retaining its definition, real adapted normalization, finite-part preservation, nonzero vacuum, and intertwining law. Put v=Z e, with e the input standard vacuum. For m in M,

    T0(m) v = Z T(Cm)e = v.                                  (D)

The source support result says that a nonzero Z T(y)e has y=iw+kb+l with l in L. It is retained. Put m=C*l, so m lies in M and C*y=w+m. If

    T(a)T(b)=c_W(a,b)T(a+b),

the exact result is

    Z T(y)e = zeta T0(C*y)v,
    zeta = c_W(iw+kb,l)^(-1) c_W0(w,m).                       (E)

Both factors are roots of unity for the source finite additive character. If the zero term is zero, use zeta=0. This is the source's zero-or-root-of-unity statement with `C*y` replacing `g B*y`. No phase is dropped. It follows simply from T(l)e=e, the mixed Heisenberg law, T0(m)v=v, and (C).

In particular, one does **not** need to establish the equality between M and the general `zeroTermLattice` in order to evaluate this specific vacuum. Inclusion C(M) subset L gives the required invariance, while the independent self-duality of M supplies the adjoint inclusion. This observation was independently checked by the architecture agent.

## Constructing the actual section

For the direct neighbour lattice above set

    sigma(w)=1_S pi^(-1) w_e.                                (F)

If w is in M, put x=diag(bar(kappa))w in M0. Since kappa=1 on S, sigma(w)=sigma(x). The pair `(sigma(w),x)` satisfies the source's `IsNeighbourVector pi delta` conditions:

1. delta sigma=sigma, because delta=1 on S;
2. the other coordinates of x are integral by (A);
3. bar(pi)x has integral coordinates by (A);
4. sigma-pi^(-1)x_e is integral because it is supported away from S, where pi is a unit and x is integral;
5. bar(eta)sigma-pi^(-1)x_t is integral by (A) on S and standard integrality off S.

Use the existing `liftVector` with coefficient sigma and vector x. More explicitly, the first factor is the linear map

    A(z)=(flipSum V V'').xFin^(-1) *
           D.liftVector u kappa (sigma(z)) (diag(bar(kappa)) z).

The kappa in `liftVector` cancels bar(kappa) in its last argument. In the source's matrix/vectorization convention the full section is

    C = A tensor (Y'.gradeZeroRows)^T.

Its isotropic coefficient a has zero coordinates in the positive-grade summand; at each removed plane it is the row functional `flipScale * u * sigma`, tensor the identity on the grade-zero column space. This is the existing plane-coordinate construction with `neighbourCoeff` replaced by sigma. Thus C=i+k a and a has support on S. The hypothesis `LiftsNeighbours` gives C(M) subset L.

For the Hom-space use the same existing right factor `gradeZeroRows`; it is integral by `isIntMatrix_gradeZeroRows`. This preserves the source's Kronecker-coordinate convention. The scalar sigma is applied separately to each column. The coordinate verification of C=i+k a is the old lift-decomposition calculation with the unnecessary square matrix gamma removed.

### Shift and denominators

For y vanishing on S, a* k* y=0, so C*y=i*y. The source's shift tau=`stackedStringMapFin` satisfies C*tau=0: its restriction to the grade-zero columns is zero. The current proof of `conjTranspose_latticeLift_mulVec_stackedStringMapFin` only uses this right factor; it works for any first factor, including C.

Thus the root-of-unity formula for `finEval` has exactly the existing target translation i*y. The additional phase from the preliminary shift is c_W(tau,y), also retained.

The denominator bound can be proved locally without constructing a globally integral B. At w outside S, the map C equals i and the lattice M equals diag(kappa)L0. Hence `i_w diag(kappa_w)` has integral entries by (B). Its adjoint preserves the source's weighted denominators whenever the `MatchesDenominators` condition matches the valuations along a nonzero entry. This is precisely the elementary rowwise valuation argument in `conjTranspose_mulVec_mem_weightedTranslations`, localized at w. At w in S, y is zero.

If the existing global lemma is preferred, use

    A_away = 1_(S complement) i diag(kappa).

It is globally integral. Its columns arise from `LiftsNeighbours` applied to coefficient zero and standard basis vectors supported away from S. For y vanishing on S, `i*y=diag(kappa) A_away*y`. The weighted-denominator proof then uses the existing global lemma and `MatchesDenominators`, without any neighbour-matrix entries. Retain the existing block-diagonal identity `inv_xFin_flipSum`: the inverse framing may mix entries within a source or target block, but never across those blocks, and `selfOrConj` is constant on each. This is the small surviving support argument from `evalAt_neighbourLift_eq_zero`. All arithmetic powers, away-lattice cardinalities, and coefficient budgets stay as in the original consumer.

## Obtaining the vacuum sum without a unitary realization

The old fixed-line result is stated for gL0 and hence cannot be applied after deleting g. A short compact-average version gives the needed extension. It is an additional adapter; its code cost must be charged against the deletion.

Normalize the source ambient Haar measure mu by mu(L0)=1. The exact cocycle of T is trivial on M: M is O-stable, and multiplying an element of M by the integral trace-one coefficient keeps it in M; self-duality then kills the cocycle character. Thus T restricts to an honest action on M.

For any f in the finite part fixed by M, set `S_M f=integral_M T(m)f dmu(m)`. The source standard-vacuum projection satisfies `P_L0 f=<e0,f>e0`. Commuting T(m) through T(l), using compact Fubini and character orthogonality, gives

    S_M P_L0 f
      = integral_{l in L0} integral_{m in M} B(m,l) T(l)f
      = mu(M) mu(M intersect L0) f.

If `v_M=sum_r T(r)e0`, with r representatives for M/(M intersect L0), the existing compact-coset integral lemma gives

    S_M e0=mu(M intersect L0) v_M.

Cancel the positive finite measure of the compact open intersection:

    mu(M) f=<e0,f> v_M.                                     (G)

The finite sum v_M is M-fixed and has vacuum coefficient one, since exactly one coset is integral. Therefore v_M is nonzero; applying (G) to v_M yields mu(M)=1. Every M-fixed finite vector is then exactly its vacuum coefficient times v_M. For nonzero v=Z e that coefficient is nonzero.

All integrals use the same ambient measure, restricted to their indicated compact subgroups. The orbit map (m,l)->T(m)T(l)f is continuous into the source Banach model and has compact parameter set, hence is Bochner integrable. This justifies Fubini without treating `dataInner` as the ambient Banach norm or invoking a Hilbert-space completion. Existing relevant APIs are `setIntegral_char`, `setIntegral_eq_finsum`, `IsCompact.relIndex_ne_zero_add`, and the compact-integrability proof already used by `map_projOn_eq_integral`.

Apply (G) with the existing `neighbourCosetRep` interface. The main consumer already permits an unspecified nonzero scalar c in front of the sum. Its subsequent common factor is c times the order of `AwayLatticeQuotient`; it does not require the finite Weil multiplier of a neighbour unitary. Therefore normalization, root-of-unity coefficients, and denominator bounds remain exact.

## Source scope and honest size accounting

A lexical audit of all source files finds every occurrence of the constructions `neighbourAxis`, `neighbourScale`, `neighbourMatrix`, `neighbourCoeff`, `neighbourUnitary`, `scalingUnitary`, `latticeUnitary`, `neighbourLift`, `planeCoeff`, `isotropicCoeff`, and `latticeLift` confined to these two files:

* `New/UpperBound/Seesaw/NeighbourLattice.lean`;
* `New/UpperBound/Seesaw/AdmissibleEvaluation.lean`.

Their implementation can therefore be replaced without preserving a distant API consumer. Keep the mathematical endpoint interfaces used by `NeighbourVacuum` and the admissibility theorem.

The selected **affected** spans in `audit/replacement_regions.csv` measure 564 physical / 406 nonblank noncomment lines in `NeighbourLattice`, and 321 / 198 in `AdmissibleEvaluation`, totaling **885 / 604**. These are gross affected regions, not a claimed net saving. All generic `EdgePairEvaluation` ranges are excluded from the delivered budget because the fresh supplied-unitary proposal already removes the essential arbitrary-splitting detour.

The 885-line region includes 295 physical / 202 code lines marked as removable unitary/entry infrastructure, with the rest needing replacement by direct lattice, residue, section, and local denominator arguments. New compact fixed-line and direct-lattice proofs must be charged. A reduction of several hundred physical lines is plausible, but a compiled port and a measured net diff are required before stating it as achieved. The main simplification is a mathematical change of proof architecture: a congruence lattice and its integral section replace a constructed square unitary plus explicit matrix identities.

Do not count the finite cocycle or multiplier proof, the real normalization of zero terms, the generic support lemma consumed by `Frequency`, `NeighbourVacuum`'s exact gluing sum, or the away-lattice cardinality bound as deletions.

## Porting order and acceptance gate

1. Prove the direct M0 lattice's compactness, O-stability, self-duality, and residue representatives independently of the Weil operators. During the port, check its equality with the current lattice locally; that compatibility check need not remain in the final dependency chain.
2. Add the compact self-dual-lattice fixed-line lemma using the existing standard vacuum projection. Reuse the prior proposal's finite coordinate/column work wherever useful; do not duplicate it or credit it as new.
3. Define A and C above, prove C=i+k a, C(M) subset L, support(a) subset S, and C*tau=0. Keep `LiftsNeighbours`, `MatchesDenominators`, and `gradeZeroRows` as the same arithmetic inputs.
4. Add the generic integral-section version of translated zero-term evaluation, using the retained support lemma. It is a short algebraic consequence of (C) and the exact Heisenberg cocycle.
5. Reprove the two actual admissible-evaluation consumers and the away-from-N weighted-denominator bound. Preserve the `AwayLatticeQuotient`, `neighbourCosetRep`, and `NeighbourVacuum` endpoint contracts, including cardinalities and coefficient bounds.
6. Delete the now-unused unitary, coefficient, and integral-basis matrix construction; compile the full affected import closure; measure the actual net diff against a baseline with existing proposals applied.

A preliminary implementation budget is roughly 300--450 nonblank noncomment lines for the replacement and its generic adapters combined. This is an uncompiled estimate, not an established saving. The selected incremental source region has 604 such lines, so a port must remain below that total to demonstrate source shortening. A sensible first acceptance gate is to stay below 450 new code lines while preserving every endpoint contract; if the adapter costs exceed the region it replaces, keep the mathematical reformulation as a conceptual simplification and withdraw the line-saving claim.

## Reproducible checks

`verify_neighbour.py` checks 42 exact primitive-row/dual-line pairs over moduli 2,3,4,5,6,8,9 and coordinate ranks 2,3, including all unit choices of eta. It checks both annihilator directions, the section congruence, and residue uniqueness.

`verify_heisenberg.py` checks 10,238 exact finite operator identities in cyclotomic rings, including incompatible splitting annihilation, composite moduli, dyadic phases, and two cocycle gauges. It also checks 814 Lagrangian support/index identities. It uses integer polynomial arithmetic with denominators cleared, not floating-point matrices. The general compression identity is supporting explanation, not a required new finite-window layer for this port.

These checks test the finite identities and catch sign/cocycle mistakes. They are not a Lean implementation or a replay of the GRH proof. The local section and compact-average arguments were independently reviewed by the architecture agent; the novelty distinction was independently reviewed by the proposal auditor.

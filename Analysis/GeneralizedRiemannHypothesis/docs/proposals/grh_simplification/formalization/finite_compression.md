# Algebraic finite-projector identity

This is supporting algebra for the exact finite phase checks, not a Lean port or an additional proposed representation layer. The principal port uses the directly defined adelic lattice and integral section described in `porting_plan.md`; it does not require a new finite-window realization.

## General form (no rank or trace machinery)

Let A be a finite abelian group and W a projective representation over C whose commutator is a bicharacter b. Let I,L be isotropic subgroups, and choose honest lifts U_I:I→GL(V), U_L:L→GL(V) of the projective action. Thus the scalar corrections to W satisfy their actual cocycle equations. Suppose the two lifts agree on H=I∩L. Define

`P_I = |I|^{-1} sum_(i∈I) U_I(i)` and `P_L = |L|^{-1} sum_(l∈L) U_L(l)`.

Put `L0=L∩I^perp` and `K=I+L0`. For k=i+l with i∈I,l∈L0, define `U_K(k)=U_I(i)U_L(l)`. This is well-defined: two decompositions differ by h∈I∩L0=I∩L, where the lifts agree. Cross factors commute because L0⊆I^perp. Therefore U_K is an honest representation and its average P_K is defined.

The exact operator identity is

`P_I P_L P_I = (|L0|/|L|) P_K`.

Proof: expand the three averages. Commuting U_L(l) through U_I(j) gives b(l,j). Substitute u=i+j. The inner sum over j is |I| if l∈I^perp and zero otherwise. Consequently

`P_I P_L P_I = (1/(|I||L|)) sum_(u∈I,l∈L0) U_I(u)U_L(l)`.

The surjection I×L0→K has kernel {(h,-h):h∈I∩L}, so every fiber has |I∩L| elements. The displayed sum is `|I∩L| |K| P_K`. Since `|I||L0|=|I∩L||K|`, the factor is |L0|/|L|.

No positivity, irreducible representation, trace, character degree or nondegeneracy assumption is used in this operator identity. It only uses exact cocycle-compatible lifts, character orthogonality and finite fiber counting.

If the lifts disagree on I∩L, some h in the intersection gives U_I(h)=z U_L(h) with z≠1. Since P_I U_I(h)=P_I and U_L(h)P_L=P_L, one has P_I P_L=z P_I P_L and hence P_I P_L=0. The triple compression vanishes.

## Perfect-pairing Lagrangian specialization

Suppose b is nondegenerate and L=L^perp. Restriction of b gives a perfect pairing between the image of I in A/L and L/L0; equivalently

`|L|/|L0|=|I|/|I∩L|`.

Hence `|K|=|L|`, K is Lagrangian, and

`P_I P_L P_I = (|I∩L|/|I|) P_K`.

If W is the irreducible Heisenberg representation, P_L and P_K have rank one. This consequence can be added only where a source consumer requires uniqueness of a vacuum line. It is unnecessary for the finite sum identity.

## Translated-vacuum support

Assume initially compatible lifts. Translating the L-vacuum by W(y) twists its L-lift by b(y,l), with convention-dependent inversion immaterial to the vanishing criterion. Compatibility with I holds iff b(y,h)=1 for all h∈I∩L. Thus the nonzero support is

`y∈(I∩L)^perp = I^perp+L`.

When compatibility holds, the reduced vector is stabilized by the induced lift on K/I. To identify a particular source vector, one must still fix an overall scalar/phase or use an existing existential nonzero-scalar endpoint. Projector equality alone does not identify a normalized vector.

## Novelty boundary

Finite character orthogonality and weighted transporter averages are already in the earlier coefficient-contraction proposal. No novelty or incremental source savings are claimed for this supporting identity itself. The proposed source change is the no-unitary congruence-lattice and integral-section interface in `porting_plan.md`, beyond the supplied-unitary shortcut in the fresh Weil proposal. The underlying stabilizer mathematics is classical; Hostens–Dehaene–De Moor (2005), arXiv:quant-ph/0408190, is relevant primary background for arbitrary finite local dimension.

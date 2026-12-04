# CDFBridge independent correctness and complexity audit

Supplementary proof-review notes. These record a second derivation and the corner cases checked during review. The paper supplies the final notation; the delivered implementation uses an unpadded skeleton, although these notes also describe the equivalent padded convention.

## 1. Definitions that avoid off-by-one problems

Use support coordinates `x[0] < ... < x[n-1]`, and define the formal sentinel
`x[n] = x[n-1]`. If the balanced skeleton pads to `N`, set every padded weight
to zero and every sentinel coordinate `x[n],...,x[N]` equal to `x[n-1]`.
Let `g_i=x[i+1]-x[i]`, so the last real leaf and every padded leaf have zero
gap. Each leaf owns its outgoing geometric gap.

For normalized probability vectors `p,q`, let

`D_i = sum_{j<=i} (p_j-q_j)`, and `D_{-1}=0`.

A node `I=[l,r)` is entered with `delta=D_{l-1}` and exits with
`D_{r-1}=delta+P_I-Q_I`. Its signed area is the integral over
`[x[l],x[r]]`, namely `A_I=sum_{i=l}^{r-1} g_i D_i`.
The integrated gap `H(x)=integral_{-infinity}^x (F_P-F_Q)` enters the node at
`H(x[l])` and exits at `H(x[r])`. Atom jumps alter D, but not H.

During comparison, divide each effective handle scalar by its root total.
The resulting normalized scalar multiplies the immutable core where this is certified. Do not mix raw core totals with normalized handle
totals when carrying delta.

## 2. Monotone-node stopping rule

If aligned handles share a core with underlying nonnegative weights `u_i`,
then their difference on I has the form

`p_i-q_i = gamma*u_i`.

Thus `D_i=delta+gamma*S_i` with `S_i=sum_{l<=j<=i}u_j`. Since `S_i` is
nondecreasing, the local sequence of cumulative gaps is monotone. Exactly
the same conclusion holds if one marginal has zero mass on I: use the other
marginal's core as template. If both have zero mass, D is constant.

If `delta>=0` and `D_out>=0`, assign sign `s=+1` and aggregate the whole node.
Otherwise, if `delta<=0` and `D_out<=0`, assign `s=-1` and aggregate it.
Otherwise the endpoint signs strictly differ, so descend. A leaf is handled
directly using the sign of its **outgoing** gap value `D_i`; the incoming
value belongs to the preceding geometric gap. The leaf case must terminate
even if the atom jumps strictly across zero.

If there is no proportionality or one-zero certificate, recurse even when
the two endpoint signs agree: there can be hidden internal sign changes.

Both-zero nodes must not be skipped. They contribute `abs(delta)*L` to W1,
where `L=x[r]-x[l]`, and `delta*L` to the signed area.

## 3. Constant-time signed area

For one raw weight vector on I, let

`M=sum w_i`, `X=sum x_i*w_i`, `L=x[r]-x[l]`.

Reversing the order of summation gives

`sum_{i=l}^{r-1} g_i * sum_{j=l}^i w_j = x[r]*M-X`.

Consequently the signed CDF-gap area is

`A_I = delta*L + (x[r]*M_P-X_P) - (x[r]*M_Q-X_Q)`

when M and X are already normalized. The formula is valid without a
proportionality certificate; that certificate is only what proves a uniform
sign and hence `W1_I=s*A_I`.

At every accepted internal node the extrema of D are its incoming and
outgoing values, since D is monotone. At a leaf include D_out explicitly;
D_in was already seen, but including it again is harmless. The global initial
and final zero values must be included.

H is monotone on each accepted sign node, because its derivative D has one
weak sign there. Therefore its minimum and maximum on the node occur at its
two geometric endpoints. Maintain the signed-area prefix and test those
endpoints. There is no need to store a convex hull of H.

## 4. Sharp traversal bound

Let b be the number of distinct strict interior edit endpoints after a common
ancestor on the two branches. Point assignments contribute boundaries of
their singleton interval. An entire-universe scaling contributes no boundary.
The b boundaries partition the universe into at most b+1 cells.

Inside every nonsingleton cell, both descendants are scalar multiples of the
same ancestral nonnegative vector. Point assignments are isolated in singleton
cells, where the gap is trivially monotone. Thus D is monotone within each
cell, including the transition from its incoming D value to its last outgoing
D value. This remains true after zero multipliers and does not require the
ancestral vector to have positive entries.

For each cell whose endpoint gap values strictly straddle zero, choose one
crossing **leaf**:

* For an increasing cell, the first t with `D_t>=0`.
* For a decreasing cell, the first t with `D_t<=0`.

Any interval contained in that cell whose endpoint gap values strictly
straddle zero contains this selected leaf. This holds when a jump skips over
zero and when an arbitrarily long plateau of exact zeros lies between the
negative and positive values. A single crossing leaf suffices; two zero
plateau boundaries are not required.

Every expanded internal skeleton node is of one of two kinds:

1. Its interval strictly contains an edit boundary.
2. Its interval lies inside one edit cell and strictly straddles zero, so it
   contains that cell's selected crossing leaf.

To justify this dichotomy, a node with no strict interior edit boundary has a
shared core: every edit either misses it or completely scales it, except a
complete assignment at a universal-core leaf. It can therefore expand only
for a zero crossing. A larger proportional node that spans several edit
cells is already charged to kind 1 if it expands.

There are at most b boundary paths and b+1 crossing-leaf paths. At depth d,
the number of charged nodes is at most `min(2^d,2b+1)`. Summing over the
balanced height gives

`O(1 + (b+1)*log(1+N/(b+1)))`.

For k>=1, use b<=2k and cap by the O(N) skeleton size to get
`O(1+k*log(1+n/k))` for all k, including k>>n. Treat k=0 separately:
the normalized versions are identical at the root, so the traversal is O(1).
More generally b=0 implies only full scaling (or n=1 assignments), so the
normalized pair agrees and construction is O(1).

The usual depth-first recursion visits at most twice as many child nodes as
expanded nodes, plus the root. Its temporary stack is O(log n). This is a
worst-case per-pair proof, independent of branching or amortized potential.

## 5. Why the certificate is O(k), not O(k log n)

The traversal may output O(k log(n/k)) accepted tree pieces. Coalesce adjacent
pieces with the same chosen sign. Let r<=b+1 be the number of monotone edit
cells. The true three-valued sequence `sign(D_i)` has at most 3r runs, because
each monotone cell contains at most a negative, a zero, and a positive run
(in either orientation).

On a nonzero run the algorithm's assigned sign is forced. On a maximal zero
run, only its first and last accepted tree pieces can extend outside that
run and inherit a nonzero endpoint sign. Every accepted piece entirely in
its interior has both endpoint gaps zero and receives +1 by the tie rule.
Therefore each true sign run yields at most three assigned-sign pieces.
The safe coarse bound is `9r<=9(b+1)` retained pieces, hence O(k+1) records.
This bound is deliberately generous; constants are not relevant to the claim.

CAUTION: do not claim at most two assigned-sign pieces per edit cell without
additional canonical zero handling. An all-zero cell may lie between two
negative cells. One accepted block extending from the left can assign its
initial part a negative sign, interior zero blocks receive +1, and a block
extending right can assign its final part a negative sign. This does not
affect correctness or the O(k) theorem.

For k=0, W1=0 and one constant potential suffices (the algorithm's choice
of slope -1 also gives a valid witness because P=Q; choosing constant zero
may be nicer for presentation).

## 6. Optimal potential and proof certificate

Set `f(x[0])=0` and give f slope `-s` on each coalesced sign interval.
Extend f constantly outside the support interval. Then f is 1-Lipschitz and

`sum_i f(x_i)*(p_i-q_i) = -sum_i D_i*(f(x_{i+1})-f(x_i))`

`= sum_i g_i*abs(D_i) = W1`.

The first equality is discrete summation by parts, using total mass zero.
Every transport plan has cost at least the displayed difference of expected
potentials by the Lipschitz inequality. A monotone quantile coupling attains
the CDF-area formula, or this can be shown by the usual signed flow on the
path. Thus the compressed potential is an exact dual witness.

At points where D=0 the choice of slope is not unique. Either ±1 is valid;
zero slope is also valid but using it may introduce a third piece per cell.

Potential lookup can use binary search over the O(k) coalesced pieces, with
cached starting value and slope, in O(log(k+2)). It is a subgradient with
respect to normalized probability masses. Normalization of raw weights is
nonlinear, so do not call `(f_j-E_P f)/W` a global convex subgradient in raw
weights without qualification. It is a differential/Clarke statement with
extra care at ties.

## 7. Order tests and orientation

Define `P <=st Q` to mean that P is stochastically no larger than Q. Then it
is equivalent to `F_P>=F_Q`, hence `min D>=0`. Economic phrasing such as
"P dominates Q" often uses the opposite orientation and should be avoided
unless explicitly defined.

For convex order,

`P <=cx Q iff E_P X = E_Q X and H(x)<=0 for every x`.

The sign is easy to check with P concentrated at 0 and Q equally at ±1:
P is less variable, while H is negative between -1 and 1. Since the algorithm
computes max H exactly, the test is mean equality and max H<=0. Outside the
finite support, H is initially 0 and finally `E_Q X-E_P X`, so no missing
tail condition remains under equal means.

For completeness, increasing-convex order can also be tested:
`P <=icx Q iff max_x H(x) <= H(+infinity)=E_Q X-E_P X`.
This follows from stop-loss differences. It is optional; the paper need not
include every derived operation.

## 8. Optional integrated squared CDF gap

One additional constant-size summary enables the integrated squared CDF gap:

`T=sum_{i<j} w_i*w_j*(x_j-x_i)`.

For adjacent L,R,

`T=T_L+T_R+M_L*X_R-X_L*M_R`.

Scaling weights by c multiplies M,X by c and T by c^2. Put
`A=x[r]*M-X`. Then

`B=sum_i g_i*S_i^2 = M*A-T`.

Indeed `T=sum_i g_i*S_i*(M-S_i)` by counting separated pairs. On a
proportional block `D_i=delta+gamma*S_i`, so

`sum_i g_i*D_i^2 = delta^2*L + 2*delta*gamma*A + gamma^2*B`.

This statistic needs no sign refinement at all. It can nevertheless be
accumulated on the same sign-refined traversal at the same asymptotic cost.
Twice this integrated squared gap equals
`2 E|X-Y| - E|X-X'| - E|Y-Y'|` for real-valued independent draws.
Call the quantity "integrated squared CDF gap" or "squared Cramér distance";
the usual empirical two-sample Cramér-von Mises statistic uses a different
integration measure and should not be conflated with it.

## 8a. Reusing a certificate on unrelated versions

Suppose the compressed continuous potential phi has S affine pieces. Store
it as an **atom-index partition** `J_j=[a_j,a_{j+1})` covering all indices
`0,...,n-1`, and coefficients `(alpha_j,beta_j)` such that

`phi(x_i)=alpha_j*x_i+beta_j` for every i in J_j.

Continuity makes ownership of atoms at a breakpoint irrelevant to the value.
However the last atom must be included: `x[n-1]` has zero outgoing geometric
gap but can carry positive probability. If zero-length potential pieces are
discarded for display, assign the last atom to the preceding affine formula
or the constant extension at the right endpoint. Do not drop its mass.

For any independently built positive-total version R on the same coordinate
skeleton,

`E_R phi = (sum_j alpha_j*X_R(J_j)+beta_j*M_R(J_j))/M_R(all)`.

Run one left-to-right synchronized traversal against the sorted piece
boundaries. A node wholly inside one piece is evaluated from its cached M,X;
otherwise recurse. Maintain a piece cursor so no binary search is performed
at every visited node. Every expanded node strictly contains one of the
`b_phi<=S-1` piece boundaries, yielding

`O(1+b_phi*log(1+n/b_phi))` when b_phi>0, and O(1) when b_phi=0.

The commonly stated `O(1+S*log(1+n/S))` is a valid looser bound. No shared
ancestry or edit log is needed for R. The same holds independently for T,
and the 1-Lipschitz property gives the reusable certified lower bound

`abs(E_R phi-E_T phi) <= W1(R,T)`.

Use the absolute value; the signed difference is also a lower bound but is
weaker and may be negative. The original source pair attains equality, while
arbitrary pairs only receive a lower bound. Computing expectations of a
piecewise affine function from moments is a standard range-aggregation
technique. The new operation bundle is obtaining a small *optimal* potential
from related versions, then reusing it as a screening certificate on arbitrary
versions.

## 9. Suggested adversarial checks

1. n=1; all scalar updates; distinct raw totals but identical normalization.
2. n not a power of two and coordinates that are negative or highly irregular.
3. Both-zero interior blocks entered with nonzero D; their W1 is nonzero.
4. One-zero blocks with a strict crossing; no proportional division by zero.
5. A leaf whose atom changes D from strictly negative to strictly positive.
6. A long zero plateau bracketed by opposite signs, in both orientations.
7. Identical endpoints but oscillating internal D in an unmatched node:
   the implementation must recurse.
8. Long cancelling edit histories whose roots fail pointer equality: correctness
   must hold; the theorem does not promise semantic edit-distance sensitivity.
9. A huge single interval rescaling: all normalized masses can change but
   boundary/crossing count stays constant.
10. Verify duality independently by dense `sum f_i*(p_i-q_i)` and all adjacent
    Lipschitz inequalities, not merely by repeating the same W1 routine.
11. Verify stochastic/convex order against dense D,H, including orientation.

## 10. Literature and novelty guardrails

The CDF-area identity is classical: S. S. Vallender, Calculation of the
Wasserstein Distance Between Probability Distributions on the Line, Theory
of Probability and its Applications 18(4):784-786, 1974,
https://doi.org/10.1137/1118101 . The primary archive explicitly states the
L1-CDF identity: https://www.mathnet.ru/eng/tvp4387 .

Integrated CDFs and convex order are classical. Useful primary exposition:
Alexander A. Gushchin and Dmitriy A. Borzykh, Integrated quantile functions:
properties and applications, Modern Stochastics: Theory and Applications
4(4):285-314, 2017, https://doi.org/10.15559/17-VMSTA88 ; full text
https://www.vmsta.org/journal/VMSTA/article/99/text .

Related but different sublinear EMD model: Anne Driemel, Morteza Monemizadeh,
Eunjin Oh, Frank Staals, David P. Woodruff, Range Counting Oracles for
Geometric Problems, SoCG 2025, https://doi.org/10.4230/LIPIcs.SoCG.2025.42 .
It is an approximation from orthogonal range-counting queries, not an exact
persistent edit-sensitive pair index.

Targeted searches did not locate the specific CDFBridge operation bundle,
but cannot establish worldwide priority. The precise contribution is the
shared-proportional-core traversal refined at monotone CDF crossings, the
sharp boundary-sensitive theorem, and the retained dual/order certificates.
It explicitly extends RatioBridge rather than claiming its proportional
representation as new.

Two other candidate families were rejected as prior-art traps. Persistent
string concat/split/equality/LCP already has sophisticated logarithmic or
better bounds (Gawrychowski et al., Optimal Dynamic Strings,
https://arxiv.org/abs/1511.02612). Interleaved class merges and rank splitting
already occur in mergeable dictionaries (Iacono--Özkan 2010; Karczmarz SWAT
2016, https://doi.org/10.4230/LIPIcs.SWAT.2016.7 ; SIZE-SPLIT augmentation in
Minimum Chain Cover in Almost Linear Time, ICALP 2023,
https://doi.org/10.4230/LIPIcs.ICALP.2023.31). Naively making the latter fully
persistent invalidates its amortized-potential accounting.

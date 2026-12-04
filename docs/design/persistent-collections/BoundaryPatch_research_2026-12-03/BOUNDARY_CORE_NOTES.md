# Exact boundary-mask core: invariants and proofs

This document describes `src/boundary_avl.py`. The complete data structure also
needs a representation of the current values; the mask alone records only
equality versus one fixed baseline, and cannot distinguish two unequal values.

## Representation

For a bit vector `d[0:n]`, let its internal change set be

\[
T(d)=\{i:1\le i<n,\ d_{i-1}\ne d_i\}.
\]

The mask is `(n, first, T)`, with `first=d[0]` when `n>0`. The empty mask has
`first=0` and an empty tree. All boundaries lie strictly inside the universe.
An immutable AVL search tree stores the boundaries as keys.

At every node, besides the usual height and subtree size, store the alternating
sum of its keys in their in-order order. For ordered keys
`b_1 < ... < b_m`, this is

\[
A(b_1,\ldots,b_m)=\sum_{j=1}^{m}(-1)^{j-1}b_j.
\]

The summary concatenation law is

\[
(m,A)\star (q,C)=(m+q,\ A+(-1)^m C).
\]

This law is associative because it is the exact summary of list concatenation.
For a node with key `b`, a left subtree of size `m`, and alternating sums `A_L`
and `A_R`, the stored alternating sum is

\[
A_L+(-1)^m(b-A_R).
\]

For mask coordinates in `[0,n)`, every stored alternating sum is between `-n`
and `n`: pair adjacent terms, whose intervening intervals are disjoint. Counts,
keys, masses, and summaries therefore occupy `O(log(n+1))` bits. The claims are
word-operation bounds, not constant-time claims about unbounded Python integers.

## Exact bit, mass, rank, and select

For position `i`, the bit is the initial bit XOR the parity of the number of
boundaries at or before `i`. This is one order-statistic search.

Let `m_x` and `A_x` summarize boundaries strictly below `x`. The prefix mass is

\[
M(x)=p x+(1-2p)\big((m_x\bmod 2)x-A_x\big),\qquad p=d_0.
\]

To prove the identity, each boundary `b_j<x` contributes a signed suffix of
length `x-b_j`, with signs alternating from `+1` if `p=0` and from `-1` if
`p=1`. The alternating sum of `m_x` copies of `x` is `(m_x mod 2)x`.

An ordered AVL traversal accumulates the summaries of wholly accepted left
subtrees. It finds `(m_x,A_x)` in `O(log(|T|+2))` time. Whole-mask mass uses the
root summary and is constant time. A range mass is `M(r)-M(l)`.

Selection is one tree descent, not a binary search on rank. At a node with
boundary `t`, maintain an active coordinate interval `[lo,hi)` and the bit `p`
at its left end. If the node's left subtree has parity `q` and alternating sum
`A_L`, then the one-mass strictly to the left of `t` is

\[
W_L=p(t-lo)+(1-2p)(q t-A_L).
\]

For zero-based requested one-rank `k`, descend left if `k<W_L`. Otherwise
subtract `W_L`, set `lo=t`, change the incoming bit to `p XOR q XOR 1`, and
descend right. At an empty subtree the active interval is uniform; validity of
the original request guarantees its bit is one, so the answer is `lo+k`.
Every iteration follows one child of an AVL node, proving logarithmic time.

If the initial bit is zero, one-runs begin at boundary ranks `0,2,4,...` and
end at ranks `1,3,5,...`, using `n` when the last endpoint is missing. If the
initial bit is one, the first run begins at zero, and subsequent runs begin at
boundary ranks `1,3,5,...`; ends are at ranks `0,2,4,...`. Hence run selection
uses at most two ordinary order-statistic descents.

## Exact aligned splice

Let `a` be the target mask and `s` the source mask, both on `[0,n)`. For
`0<=l<r<=n`, define the result by copying `s[l:r]` into `a`. Its boundary set is
the disjoint union of:

1. target boundaries strictly below `l`;
2. boundary `l`, if `l>0` and `a[l-1] != s[l]`;
3. source boundaries strictly between `l` and `r`;
4. boundary `r`, if `r<n` and `s[r-1] != a[r]`;
5. target boundaries strictly above `r`.

Its initial bit is `s.first` if `l=0`, otherwise `a.first`.

For a boundary not at a splice endpoint, both adjacent bits come from the same
input, so its membership is inherited exactly. At each endpoint the displayed
condition is precisely the definition of a boundary. This proves the formula
including splices whose endpoints themselves used to be boundaries.

Four AVL splits isolate the exterior and interior sets. A constant number of
ordered joins/catenations assemble them. At most four bit searches compute the
endpoint conditions. An AVL join descends along the taller tree until heights
differ by at most one; its time is the initial height difference plus one.
The joins used while unwinding one AVL split telescope along its search path,
giving logarithmic total split time and allocation. Thus splice time and new
nodes are

\[
O(\log(|T(a)|+2)+\log(|T(s)|+2)).
\]

In particular this is `O(log(n+1))`. The number of imported boundaries is not
charged: all fully contained source subtrees are shared. Empty splices return
the target handle; a whole-universe splice returns the source handle, both in
constant time. Retained inputs remain immutable.

## Static templates for literal paint versus a fixed reference

Let `B[0:n]` be immutable. Painting every position to a literal color `c`
would produce dirty bit `D_c[i]=[B[i]!=c]`. Complementation does not change a
boundary set, so

\[
T_c=\{i: [B[i-1]=c]\mathbin{\mathrm{XOR}}[B[i]=c]\}.
\]

If `B[i-1]=B[i]`, this position belongs to no `T_c`. If the two baseline colors
are distinct, it belongs to exactly two: the old color's list and the new
color's list. Consequently

\[
\sum_c |T_c| = 2\,|\{i:B[i-1]\ne B[i]\}|\le 2(n-1).
\]

One left-to-right scan appends boundaries to per-color lists in sorted order.
Constructing each template AVL by median recursion takes total linear work and
allocates exactly the number of template boundaries. A template's initial bit
is `[B[0]!=c]`; a color absent from `B` has the uniform-one template. The empty
baseline has the empty template for every color.

The template space is deterministic `O(n)` words. With already interned/dense
colors, or expected constant-time hash lookup, grouping the lists is linear.
With arbitrary comparable color keys and deterministic sorted lookup, label
indexing can take `O(n log n)` preprocessing; do not call the entire build
unconditionally linear in the comparison model. Once a color template has been
found, a partial paint is exactly the aligned splice proved above. Whole-array
paint shares its template in constant time **after template lookup**. A caller
can expose prepared literal handles to make this distinction explicit.

Reset uses the uniform-zero template. Copying an aligned interval of values
from another retained version with the same fixed baseline uses that version's
dirty mask as the splice source. Arbitrary-offset copying does not satisfy this
rule because the reference values at source and destination can differ.

## Reporting and storage limits

For `r` maximal one-runs, the number of boundaries is at most `2r`; if `r=0`
there are no boundaries. One full in-order traversal therefore emits the run
endpoints in `O(r+1)` time. A clipped interval query starts with a logarithmic
search and then enumerates its internal boundaries, taking
`O(log(|T|+2)+r)` time. Output consists of endpoint pairs, not all dirty values.
Materializing all dirty values still takes time proportional to their count.

The boundary method does not give arbitrary cross-version value equality,
history-independent canonical handles, or free replacement of the immutable
baseline. It also does not invent AVL split/join, path copying, run-length
encoding, or rank/select. Its proposed contribution is their exact assembly
with the linear-total-size literal-template family and endpoint splice rule.

## Core validation

Run:

```sh
python3 -m unittest discover -s tests -p test_boundary_avl.py -v
```

The six test groups include all 511 bit vectors of lengths zero through eight,
all their range mass and clipped-run queries, all 21,504 five-position
source/target/range splices, 2,500 branching copy operations, 2,200 branching
ordered-set edits, persistence checks, and a dense source slice importing more
than 10,000 boundaries with logarithmic measured node work.

These executable checks validate the implementation against explicit vectors
and Python sets. They are not a machine-checked proof of the asymptotic theorem.

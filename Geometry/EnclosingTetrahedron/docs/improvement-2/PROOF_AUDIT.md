# Proof audit

Statement: for every convex body K in R^3, m(K) <= (144/17)|K|; equivalently r >= 51/16 in
minimum-enclosure position. The proof is analytic up to Proposition 5.3, which is a finite statement proved
by an exact certificate. It is not a proof-assistant formalization.

## Chain of the argument

1. **Lemma 2.1 (mixed area measure of polytopes).** V(K,A,B) = (1/3) sum_u v(F(A,u),F(B,u)) h_K(u); the
   weighted normals sum to zero. Standard (Schneider, Sec. 5.1); a direct derivation by expanding the facet
   areas of A + eps B is indicated.
2. **Lemma 2.2 (four normals).** Volume H^3/(6 det) of the tetrahedron with zero-sum normals supporting K.
3. **Lemma 2.3 and normalization.** Existence of a minimum enclosure, facet centroids in K, P <= K <= S = -3P,
   opposite tetrahedron of ratio L = 1 + sum a_l, 3 <= L <= r. Same as in the supplied reports; reproved.
4. **Theorem 1.2.** Sublinearity of h_K gives sum_g h_K(w_g) <= 3 V(K,A,B) <= 3|K|; then Lemma 2.2.
   Only nonnegative weights are used; A, B need translates in K only for the last inequality.
5. **Lemma 4.1 (chord identity).** Affine in q; checked at the four vertices; the relative sign at v_l and
   v_i comes from interchanging two vertices in a determinant.
6. **Lemma 4.2 (arc sums).** Each atom of S(P,Q,.) on the open arc of an edge e of P equals
   (sigma/2) e x (p^- - p^+); consecutive atoms telescope; the end points are the unique minimizers of z_l
   and z_i. Faces of Q that are edges parallel to e have zero mixed area with e and do not disturb the
   telescoping. The global sign is fixed by positivity.
7. **Theorem 1.3.** Three disjoint open arcs and the rest of the sphere form the partition; determinant of a
   zero-diagonal 3x3 matrix; non-strict case by the explicit perturbation q_x + eta (v_m - v_x), which
   increases every G_xy by eta; the inequality with V(K,P,Q) does not need Q inside K, so the limit is legitimate.
8. **Corollary 4.4.** r^3 >= 27 T in minimum-enclosure position.
9. **Lemma 5.1.** -a_i <= xi_li <= 1, row sums 1 + a_l, sum a_l >= 2.
10. **Proposition 5.3 (finite statement).** Proved by the certificate (below).
11. **Theorem 1.1.** Relabel so that a_3 = min a_l and a_0 >= a_1 >= a_2; then a_0+a_1+a_2 >= 3/2. Case (L): r >= L >= R.
    Case (S): r^3 >= 27 tau >= R^3 (integer comparison printed by the verifier).

## What the verifier checks

- The token stream is a complete binary tree (all tokens consumed, every branch ends in a leaf).
- Root box [0,4]^3 x [-4,4]^6; children are exact dyadic bisections (midpoint exactness asserted).
- At every node the box is contracted by rules that are consequences of the hypotheses of Proposition 5.3
  (listed in Section 6.1 of the paper and in the source of `verify_certificate.py`).
- Leaf (E): the contracted box is empty. Leaf (L): lower end points give a_0+a_1+a_2 >= R-1.
  Leaf (S): for the named triple all six lower bounds of G_xy are >= 0 and the product bound is >= tau.
  The role of index 3 is always a vertex; this is enforced.
- R^3 <= 27 tau.
- All arithmetic is integer arithmetic in units of 2^-40 (Python integers are unbounded).

Recorded result: tau = 6/5, R = 51/16, 2,324,902 internal nodes, 2,324,903 leaves, all checks passed.

## What the verifier does not check

- The geometric lemmas and Theorem 1.3 (proved in the paper).
- That the model of Proposition 5.3 is implied by the geometry (Lemma 5.1 and the relabelling in the proof
  of Theorem 1.1).
- The search program is irrelevant for correctness: the verifier re-proves every leaf.

## Independent cross-checks (floating point, not part of the proof)

- `sanity_checks.py`: sum_g h_K(w_g) <= 3|K| on thousands of random polytopes containing P (largest ratio
  observed 0.989); the cube example gives exactly (9/2)|K|; random sampling of Proposition 5.3 with an
  independent implementation of the triples.
- A falsification test of Theorem 1.3 against bodies whose minimal enclosing tetrahedron is known (cube,
  tetrahedron): a numerical maximization of |P|^2 T over tetrahedra P and triples inside K never exceeded
  |K|^3/m(K) (largest values found: 10.36 against 14.22 for the cube, 6.78 against 7.11 for the
  tetrahedron); for the cube the bound is attained by the explicit configuration of Example 4.5.
- A smaller certificate for the weaker pair tau = 11/10, R = 99/32 (152,518 leaves, bound 96/11 = 8.7273)
  was generated and verified in the same way before the final run.

## Limits

- Section 8 of the paper (values 7.862 and 7.1433) is numerical evidence and conjecture, not theorem.
- The literature check is targeted (see SOURCES.md); no priority claim is made beyond the supplied reports.

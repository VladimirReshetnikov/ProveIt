# Independent review: exact projective registration and related results

Research date: December 3, 2026 (America/Los_Angeles).

## 1. Scope

The objects are two **aligned**, equal-length sequences A and B in the
projective line P^1(F), for a commutative field F. An outlier is an index i
at which a single chosen projectivity g fails the exact equation
g(A_i)=B_i. This is neither approximate real-valued fitting nor the search
for unknown point correspondences. PGL_2(F) acts sharply 3-transitively.
All field-operation bounds inherit the main paper's arithmetic model.

The functions in code/registration.py use the existing persistent rope.
They do not modify its implementation. The supplied token backend scans
for LCP, so executable timings do not demonstrate the asymptotic query
bound obtained with the exact dynamic-string backend in the paper.

## 2. Fixed-map LCP lemma

Let ell be the ordinary LCP of the two canonical invariant token words.
Let (p_j,a_j), j=1,2,3 where available, be the first occurrences of the
first three distinct values of A. For every p_j < ell, the corresponding
event in B has the same position; call its value b_j. Then

    LCP_g(A,B) = min(ell, min { p_j < ell : g(a_j) != b_j }).

An empty inner set has minimum infinity. This formula also applies when
the sequence lengths differ, with ell bounded by the shorter length.

Proof. Equal invariant prefixes have matching equality patterns before
the third distinct point. After three distinct points they are related
by the unique projectivity determined by those points. Therefore, until
the first failing anchor check, g explains the entire prefix. If the
token words first differ at ell and g explained position ell as well,
invariance would force their token prefixes through ell to agree, a
contradiction. If a failing anchor exists earlier, all earlier positions
use earlier anchors or are already forced by them, so that event is the
first mismatch. Only one token LCP and at most three point evaluations
are used. In the main theorem this is an O(1) whole-handle query.

The whole-handle fixed-map equality test is the simpler special case:
require equal lengths and equal invariant words, then verify g on the
cached first at most three distinct correspondences.

## 3. Infeasibility certificate of size at most four

For equal-length non-equivalent A,B let ell be their projective LCP.
Take the first at most three distinct-source event positions strictly
before ell, together with ell itself. These at most four aligned pairs
cannot all be fitted by one projectivity.

If the prefix has fewer than three distinct points, failure at ell must
contradict the partial injective correspondence: a repeated source has
an inconsistent image, or a new source has an already used image. If
the prefix has three distinct points, those correspondences determine
one projectivity, which fails at ell. Conversely, any feasible prefix
admits a witness, with a unique witness once three distinct points occur.

Returning the certificate's indices uses the invariant LCP and cached
heads only; returning the actual mismatch values additionally uses
coordinate access. The four-point upper bound is sharp when F has at
least four elements: use (infinity,0,1,a) and (infinity,0,1,b) with
distinct a,b outside {0,1}. Every three-point subproblem has a solution
but the four-point problem does not. For F_2 and F_3 there are special
small-alphabet simplifications; the upper bound remains valid.

## 4. Polynomial bounded-outlier search

Maintain a state consisting of:

- a pair of ropes with the same deleted positions;
- r <= 3 certified inlier pairs with distinct sources and distinct targets;
- a remaining deletion budget b;
- a persistent map from surviving ranks to original offsets.

Complete the r source and target frames to ordered triples and construct
the unique projectivity g between those completed triples. Compute the
first mismatch i of g on the surviving pair by the preceding lemma.
If there is no mismatch, return g. Otherwise branch as follows:

1. If b > 0, delete position i from both ropes and decrement b.
2. If the new pair is compatible with the accepted inliers and r < 3,
   accept it as a new inlier constraint and increase r.

The second branch exists exactly when its source and target are both
new to the accepted frames. A mismatching pair cannot be a compatible
redundant constraint: every extension of the accepted pairs already
satisfies such a constraint. Three accepted pairs determine g uniquely,
so no feasible inlier branch is possible at r=3.

### Completeness

Suppose a feasible map f survives in a state, meaning that f satisfies
all accepted inliers and has at most b mismatches among the surviving
pairs. If f rejects the chosen mismatching pair, the deletion branch
preserves f. If f accepts it, the inlier branch is feasible; it adds a
distinct source and target, and r cannot already equal three because
then f would equal g. Thus one branch always preserves f. The search
terminates and finds a map exactly when one exists within the budget.

### Number of states

A root-to-state path contains at most k deletion choices and at most
three inlier choices. Encoding the choices as D and I bounds the number
of examined states by

    B(k) = sum_{r=0}^3 sum_{d=0}^k binomial(d+r,r)
         = sum_{r=0}^3 binomial(k+r+1,r+1)
         = O((k+1)^4).

This avoids the weaker 4^k bound from branching on an infeasibility
certificate. Each state uses one fixed-map LCP, constant-size field
work, and a constant number of coordinate accesses and paired deletions.
Consequently the main paper's backend gives O((k+1)^4 log H) time after
indexing, with exact answers. If a returned deletion set contains pairs
that the final map happens to fit, inspect those at most k original
positions to return the exact mismatch set. The API returns a witness
within the budget, not necessarily the one with the fewest mismatches.

### Original offsets without an extra factor of k

IndexMask represents surviving original indices in [0,n) by a binary
rank tree. Missing subtrees mean that every position in the corresponding
interval is alive. A node stores the count of deleted leaves. Removing
the i-th surviving position selects its original offset and creates
only the root-to-leaf path, in O(log(2+n)) time and space. The initial
mask uses O(1) space. Deleted offsets are kept in an immutable linked
list, avoiding copying a length-k list at every branch. The executable
includes this structure rather than a linear-time rank correction.

## 5. Checks performed

The complete test_registration.py suite passed in 45.427 seconds in this
environment. These are semantic and implementation checks, not a proof
of the main asymptotic backend theorem.

| Check | Count |
| --- | ---: |
| All binary sequence pairs through length 6 | 5,461 |
| P^1(F_2) pair representatives through length 6 | 16,792 |
| Bounded decision checks against all PGL_2 transformations | 44,529 |
| Additional F_5 pairs with nontrivial cross-ratios | 340 |
| Fixed-map LCP checks | 700 |
| Infeasibility certificates checked against every map | 16,859 |
| Persistent rank-tree branching checks | 1,600 |

For the second row the equivalence is independent relabelling of each
sequence. Since PGL_2(F_2)=S_3, restricted-growth sequences represent all
such pair orbits. This row is not a claim that every labelled pair over
the three-point alphabet was individually run. The binary row does run
every labelled pair in the stated binary subalphabet. Additional tests
cover rational arithmetic, infinity/poles, exact original outlier offsets,
deterministic results, old-version preservation, and rejected malformed
inputs. The JSON receipt is results/registration_checks.json.

## 6. Dynamic-string lower-bound reduction

Encode a character a as the four-point block (infinity,0,1,a). Encoding
commutes with concatenation, and a string split becomes a point-sequence
split at four times the offset. Any projectivity relating nonempty
encoded words fixes infinity,0,1, and hence is the identity. Thus orbit
equality of encoded words is ordinary string equality. Dividing the
projective LCP length by four and rounding down gives the ordinary LCP.

Gawrychowski, Karczmarz, Kociumaka, Lacki and Sankowski, Optimal Dynamic
Strings, arXiv:1511.02612v2, Theorem 7.1, establishes an amortized
logarithmic lower bound for at least one of concatenation, splitting or
equality in its word/cell-probe setting, even for nonpersistent strings.
The direct lower-bound proof uses an alphabet of size on the order of
the square root of its size parameter. The clean direct application
therefore uses a field large enough to embed that alphabet, with field
elements occupying O(log n) bits. A fixed-field lower bound needs an
additional binary encoding argument and should not be asserted merely
by citing this four-point reduction.

Primary source, full text and exact theorem:
https://arxiv.org/pdf/1511.02612 (pages 23-25, Theorem 7.1 on page 25).
Published paper: https://doi.org/10.1137/1.9781611975031.99.

## 7. Prior-art boundaries

Cross-ratios, invariant signatures, moving frames, and exact consensus
search are established subjects. The defensible contribution is the
repeat-safe recent-distinct-frame encoding, its constant boundary repair,
the persistent dynamic-string reduction, and the resulting query costs.
The bounded-outlier algorithm is a simple consequence of this efficient
mismatch oracle; it should not be sold as the invention of robust fitting.

Relevant primary sources inspected during this review:

- P. J. Olver, Moving frames and joint differential invariants, Regular
  and Chaotic Dynamics 4(4) (1999), 3-18. Author's bibliography and PDF:
  https://www-users.cse.umn.edu/~olver/paper.html (entry with this title).
- T. Nakai, K. Kise, M. Iwamura, K. Matsumoto, Document Image Retrieval
  Based on Cross-Ratio and Hashing (2005). Author laboratory record:
  https://publication2.imlab.jp/en/pub/349/ ; paper:
  https://imlab.jp/publication_data/349/paper.pdf . This uses static
  projective invariants and hashing for image retrieval, not the proved
  dynamic sequence operation set in this proposal.
- Cross ratio arrays: A descriptor invariant to severe projective
  deformation and robust to occlusion for planar shape recognition,
  Computers & Graphics (2021), publisher record:
  https://www.sciencedirect.com/science/article/pii/S0097849321001655 .
- J. Matousek, On geometric optimization with few violated constraints,
  Discrete & Computational Geometry 14 (1995), 365-384,
  https://doi.org/10.1007/BF02570713 . This is classical context for
  low-dimensional optimization with a small violation budget.
- T.-J. Chin, P. Purkait, A. Eriksson, D. Suter, Efficient Globally Optimal
  Consensus Maximisation with Tree Search, CVPR 2015:
  https://openaccess.thecvf.com/content_cvpr_2015/papers/Chin_Efficient_Globally_Optimal_2015_CVPR_paper.pdf .

Searches for projective dynamic strings, Mobius data structures,
cross-ratio strings, move-to-front cross-ratio coding, and dynamic
projective LCP did not reveal the same bounded-repair persistent
sequence construction. This search result supports a scoped novelty
assessment; it is not proof that no prior construction exists.

## 8. Exact nonlinear application formulas and limits

1. A basis change (u,v) -> (a*u+b*v,c*u+d*v) sends the ratio x=u/v to
   (a*x+b)/(c*x+d). Hence tracks of projective ratios from different
   bases naturally fit the data model, even if individual homogeneous
   representatives use different nonzero scales. Ordinary affine
   equivalence of the homogeneous vectors is a stricter problem.
2. On a projective line, changing perspective coordinates has exactly
   the same fractional-linear form. This gives an exact aligned
   collinear-landmark application. It does not solve general planar
   homography matching, unknown correspondence, or noisy image matching.
3. Multiplying binary-event odds by lambda != 0 sends probability p to
   lambda*p/(1+(lambda-1)*p). The matrix is (lambda,0;lambda-1,1).
   This follows directly by converting odds back to probabilities.
   The application is algebraic; it makes no statistical inference
   guarantee. If only this subgroup is permitted, check the witness's
   membership in that subgroup in addition to projective equivalence.
4. Series and parallel impedance changes are fractional-linear:
   series R sends Z to Z+R; a shunt R sends Z to R*Z/(Z+R).
   A common transformation must apply to the whole updated interval;
   arbitrary frequency-dependent coefficients cannot be treated as one
   constant-size lazy tag.
5. Gaussian optical beam parameters obey the ABCD fractional-linear
   law. An official scientific-software reference is Finesse:
   https://finesse.ifosim.org/docs/3.0a10/physics/higher_order_modes/bp_transformation.html .
   This is application context for the algebra, not a claim of numerical
   stability or speedup for a complete optical simulator.

## 9. Boundary-repair implementation issue checked

First-distinct values and their positions do not by themselves specify
the move-to-front order just before the third distinct value. For example
(a,b,a,c) and (a,b,b,c) have the same first-distinct positions and values
but different incoming frame order at c. The rope implementation obtains
the suffix frame of the relevant prefix when computing each repair, so
it handles this case correctly. There are at most three such queries,
which preserves the logarithmic update bound.

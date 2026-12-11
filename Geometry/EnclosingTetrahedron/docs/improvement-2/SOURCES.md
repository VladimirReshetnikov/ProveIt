# Sources

## Supplied reports (all dated 10 December 2026)

1. `tetrahedral_star_contacts.zip` - *A Further Improvement of the Universal Tetrahedral Enclosure Bound via
   Averaged Near-Minimal Star Contacts* (Report SC). Upper endpoint 27000/3071 = 8.791924 (r > 3.071).
   Full LaTeX source, README, audit and verification output read.
2. `tetrahedral_centroid_averaging.zip` - *Averaging Near-Minimal Tetrahedra Improves a Universal Enclosure
   Bound* (Report CA). Upper endpoint 60000/6821 = 8.796364 (r > 3.06945). README, audit, sources,
   verification output and the first sections of the LaTeX source read.
3. `tetrahedral_normal_skeleton.zip` (supplied during the work) - *Normal-Skeleton Localization and
   Linearized Four-Star Averaging* (Report NS). Upper endpoint 5625/643 = 8.748056 (r > 3.0864). README,
   audit, sources and Sections 1-4 of the LaTeX source read.

Used from the reports: the minimum-enclosure normalization P <= K <= S = -3P, the facet-centroid lemma, the
opposite supporting tetrahedron and 3 <= L <= r (all reproved in Section 2 of the paper); the volume formula
for four supporting normals; the self-contained proof that parallelepipeds have ratio 9/2 (Section 7 follows
Report SC). Report NS's normal 1-skeleton is the support of the mixed area measure S(P,K,.) used here.
Not used: star tetrahedra, contact-deficit estimates, averaging of near-minimal enclosures.

## Literature

- G. D. Chakerian, Minimum area of circumscribed polygons, Elem. Math. 28 (1973), 108-111.
  doi:10.5169/seals-29458. (Bound n^(n-1); cited as in the supplied reports.)
- A. Kanazawa, On the minimal volume of simplices enclosing a convex body, Arch. Math. 102 (2014), 489-492.
  doi:10.1007/s00013-014-0616-6. (Cited as in the supplied reports.)
- D. Galicer, M. Merzbacher, D. Pinasco, The minimal volume of simplices containing a convex body,
  J. Geom. Anal. 29 (2019), 717-732; arXiv:1707.03246. The introduction (retrieved through a web search on
  10 December 2026) states that the planar constant is 2, that the three-dimensional value is unknown, and
  discusses parallelepipeds; the arXiv abstract page was also fetched.
- M. Lassak, Parallelotopes of maximum volume in a simplex, Discrete Comput. Geom. 21 (1999), 449-462.
  doi:10.1007/PL00009432. (Cited as in the supplied reports.)
- R. Schneider, Convex Bodies: The Brunn-Minkowski Theory, 2nd expanded ed., Cambridge Univ. Press, 2014,
  Chapter 5 (mixed volumes, mixed area measures). Standard reference; not retrieved during this work.

## Search

One web search (10 December 2026) for explicit three-dimensional upper bounds for the minimal enclosing
tetrahedron and the 9/2 question returned the Galicer-Merzbacher-Pinasco paper and no explicit bound below 9.
This is a targeted check, not an exhaustive literature review. Whether Theorem 1.2 (competitor tetrahedra
from a partitioned mixed area measure) appears in the literature in this form was not established; no
priority is claimed.

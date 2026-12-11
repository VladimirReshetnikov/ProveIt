# Competitor Tetrahedra from Mixed Area Measures

**A universal three-dimensional tetrahedral enclosure bound below 8.48**

Research paper prepared for Vladimir Reshetnikov, 10 December 2026.

## Main result

For a convex body K in R^3 let m(K) be the least volume of a tetrahedron containing K and
v_* = sup_K m(K)/|K|. The paper proves, for every K,

    m(K) <= (144/17) |K|,        hence        9/2 <= v_* <= 144/17 = 8.470588235294...

In the normalization of the supplied reports this is r = |K|/|P| >= 51/16 = 3.187500
(classical: r >= 3; conjecture: r >= 6).

| Source | Upper endpoint | r > |
| --- | --- | --- |
| Classical (Chakerian, Kanazawa) | 9 | 3 |
| Report CA (`tetrahedral_centroid_averaging.zip`) | 60000/6821 = 8.796364 | 3.06945 |
| Report SC (`tetrahedral_star_contacts.zip`) | 27000/3071 = 8.791924 | 3.0710 |
| Report NS (`tetrahedral_normal_skeleton.zip`) | 5625/643 = 8.748056 | 3.0864 |
| **This paper** | **144/17 = 8.470588235294** | **3.187500** (>=) |

The upper endpoint drops by 0.277468 below the strongest supplied report (NS); the interval above 9/2
becomes 6.53% narrower. The lower endpoint 9/2 is unchanged (it is the conjectured value).

## What is new

1. **Competitor tetrahedra from mixed area measures (Theorem 1.2).** If A, B are convex polytopes with
   translates inside K and the mixed area measure S(A,B,.) is split into four pieces with vector sums
   w_1..w_4, then m(K) <= (9/2) |K|^3 / |det(w_1,w_2,w_3)|. The classical bound 9 (A = B = P, the four facet
   normals) and the sharp value 9/2 for the cube (A = B = K) are the two simplest instances.
2. **Corner-simplex inequality (Theorem 1.3).** For a tetrahedron P in K and three points of K on the three
   faces of a translated vertex cone of P, spanning with the apex a simplex Xi: m(K) <= |K|^3 / (|P| |Xi|).
3. **Finite reduction and exact certificate.** With the three points chosen among contact points of K with
   the opposite supporting tetrahedron, vertices of P and midpoints, the theorem becomes a nine-parameter
   polynomial statement, proved by a branch-and-bound tree with 2,324,903 leaves that is re-checked in exact
   integer arithmetic.

No star tetrahedra, near-minimality or contact-deficit estimates are used. From the reports the proof keeps
only the minimum-enclosure normalization and 3 <= L <= r; the "normal skeleton" of Report NS reappears as
the support of the measure S(P,K,.).

## Proved versus observed

- Proved: Theorems 1.1-1.3 (Theorem 1.1 is computer-assisted: its last step is the certificate).
- Observed numerically only (Section 8 of the paper, clearly separated): the same inequality appears to
  give r >= 3 (3/2)^(1/3) (v_* <= 7.862) with interpolated points, and r >= 3 * 2^(1/3) (v_* <= 7.1433)
  when all groupings of the measure are allowed. These are stated as conjectures.

## Contents

- `tetrahedral_mixed_area_competitors.tex`, `.pdf` - the paper.
- `certificate.bin.xz` - the branch-and-bound certificate (pre-order token stream, xz-compressed).
- `verify_certificate.py` - exact verifier; Python 3 standard library only, integer arithmetic only.
- `verification.txt` - recorded output of the verifier.
- `search_certificate.cpp` - the search program that produced the certificate (double precision; not part
  of the proof).
- `sanity_checks.py`, `sanity_checks.txt` - floating-point cross-checks (NumPy/SciPy; not part of the proof).
- `PROOF_AUDIT.md` - proof obligations, what the verifier does and does not check.
- `SOURCES.md` - supplied reports and literature.
- `SHA256SUMS.txt` - hashes of the other files.

## Reproduction

    python3 verify_certificate.py certificate.bin.xz        # exact check, a few minutes
    python3 sanity_checks.py 1.2000 3.187500                    # optional, needs numpy + scipy
    g++ -O2 -o search_certificate search_certificate.cpp     # optional: regenerate the certificate
    ./search_certificate 6 5 35 16 7 150 0 certificate.bin 0.25 && xz -9 certificate.bin
    pdflatex tetrahedral_mixed_area_competitors.tex          # twice

The arguments of `search_certificate` are tau (numerator, denominator), R-1 (numerator, dyadic
denominator), the number of point options per role (7), a depth limit, a leaf limit (0 = none), the output
file and a branching parameter.

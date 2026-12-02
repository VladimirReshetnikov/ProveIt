Exact small-instance reference code
==================================

Run from this directory:

    python3 verify_reference.py

Requires Python 3.10+ and SymPy (tested with 1.14.0).
The script writes verification_results.json with the displayed input matrices,
integer factors, minimum row counts, and enumeration statistics.

gram_reference.py implements the reduction:
  1. Enumerate bounded complementary Gram matrices.
  2. Enumerate bilinear-isotropic discriminant subgroups.
  3. Build integral unimodular overlattices by exact Hermite normal form.
  4. Recognize a cubic lattice and recover an integral Gram factor.
  5. Check B^T B = G exactly.

IMPORTANT LIMITATION:
This is classical demonstration code. Step 4 uses exact LLL followed by an
exhaustive finite unit-vector search. It does NOT implement the upstream
quantum algorithm, and its runtime is not the paper's quantum bound.
The complement enumerator is implemented for excess dimensions 0, 1, and 2.
Explicit size limits raise ReferenceLimit; they are never converted into
a conclusion of nonexistence.

minimum_factor scans dimensions in increasing order. It returns a genuine
global minimum only when it finds a factor or completes the full proven
range through n + det(G) - 1. If this range exceeds the implemented excess
dimensions and no factor was found, it raises ReferenceLimit.

Verification examples include:
  * Scalar forms 1,2,3,4,5,6,8,9,10, compared with independent direct enumeration.
  * Nonsquare versus square Gram determinants for square factors.
  * A2 and its unimodular shear by one million.
  * E8: even unimodular, hence no integral Gram factor in any dimension,
    using the proven support bound.
  * D8: its three integral unimodular overlattices include one cubic lattice
    and two even lattices. This checks that unimodularity is not mistaken
    for cubicity and that odd overlattices are retained.
  * Explicit rejection of an incomplete dimension search.
  * Equality in the Cauchy--Binet support bound.

All positive factors are verified by exact integer matrix multiplication.
The finite checks do not replace the general proof or verify the upstream
quantum lattice theorem.


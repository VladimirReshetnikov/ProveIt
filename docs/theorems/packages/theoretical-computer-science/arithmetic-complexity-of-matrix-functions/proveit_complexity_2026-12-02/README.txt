EXACT COMPLEXITY FROM THE PROVEIT THEOREM COLLECTION
Research package prepared for Vladimir Reshetnikov
OpenAI ChatGPT | 2 December 2026

START HERE
==========

papers/return_probabilities.pdf
  One return probability retains matrix-multiplication cost.
  The principal result: a sharp arithmetic exponent 9/8 for one exact
  random-walk return probability, even under strong probability promises.

papers/quadratic_paths.pdf
  Exact quadratic regularization paths with strongly polynomial delay.
  A companion result: enumerate the actual maximal affine pieces of a
  parametric strictly convex QP, with dimension-only polynomial work per piece.

Both PDFs have complete standalone LaTeX sources beside them. The archive also
contains exact rational reference programs, their saved results, an independent
path-certificate checker, source provenance, a proof-review record, and a build
script. No network access is required to read the papers or rerun the checks
once the ordinary Python/LaTeX dependencies are installed.

RESULT A: ONE EXACT RETURN PROBABILITY HAS EXPONENT 9/8
====================================================

Let D=2^d and N=2D^2. The fixed group H_d consists of triples (x,y,z), where
x,y belong to F_2^d and z belongs to F_2, with multiplication

  (x,y,z)(x',y',z') = (x+x',y+y',z+z'+y dot x').

The input is an N-entry step-probability table p, defining the N-state Markov
transition rule K(x,y)=p(x^(-1)y). It is not an explicitly supplied N-by-N
transition matrix. For any chosen 0<rho<1, put

  delta = rho/(4D^2),
  kappa = 1/N + 2D delta^2/N.

Promise positivity, reversibility p(g)=p(g^(-1)), normalization, and

  (1-rho)/N < p(g) < (1+rho)/N for every g,
  R_1(p)=p(e)=1/N,
  R_2(p)=sum_g p(g)^2=kappa.

For EVERY FIXED t>=3, computing R_t(p)=p^{*t}(e) exactly has arithmetic
exponent 9/8: an Omega(N^(9/8)) lower bound and, for every eta>0, an
O_(t,eta)(N^(9/8+eta)) upper bound. The lower bound even permits comparisons
and arbitrary C^3 scalar primitives of any fixed bounded arity. Its constant
is uniform in rho, so rho may tend to zero arbitrarily quickly with N.
The same theorem holds with the abelian quotient distribution fixed as uniform.

The accepted numerical input is the catalogued matrix multiplication result:
upper exponent 9/4 over Q and complex geometric border rank at least m^(9/4)
for the order-m matrix multiplication tensor. The new proof uses an explicit
O(N log N) Walsh transform and a rational matrix-sphere parametrization that
fixes both lower return probabilities while retaining tr(XYZ) in the third.
Finite interpolation extends the lower bound to all fixed t without increasing
the smoothness requirement beyond C^3.

There is also a strong exact-versus-approximate separation. Define
beta=N*kappa-1=rho^2/(8D^3). On the entire promised class, the constant answer
1/N has relative error at most beta^(t/2)/(1-beta^(t/2)) for t>=2.
For t=3 this is O(rho^3 N^(-9/4)). The absolute spectral gap is at least
1-sqrt(beta). Thus rapid mixing and highly accurate approximation coexist
with the exact arithmetic lower bound.

This is an exact-real scalar-operation theorem. It is not a lower bound for
arbitrary bit algorithms, numerical approximation, or a matrix-valued unit-cost
oracle. The exponent is an infimum: the upper bound does not claim that
O(N^(9/8)) itself is attained. The group orders form the explicit sequence
N=2^(2d+1), and t is fixed independently of N.

RESULT B: EXACT QP PATHS WITH STRONGLY POLYNOMIAL DELAY
====================================================

Fix a positive-definite Q and consider

  x(t) = argmin { (1/2)x^TQx + (c0+t*c1)^Tx : Ax <= b0+t*b1 }.

On a finite parameter interval, let K be the number of actual maximal affine
pieces of the unique primal solution. Assuming the catalogued strongly
polynomial LP/convex-QP algorithms, the full path can be enumerated in

  (K+1) poly(m,n)

scalar arithmetic/comparison operations, with polynomial delay and working
storage. On rational input of binary length L, total bit complexity is
(K+1) poly(L,m,n), with a uniform original-input bit-length bound.

The algorithm needs one initial QP and, per piece, one derivative LP, one QP,
and one continuation LP. For fixed right-hand sides the derivative LP can be
omitted. No genericity, strict complementarity, independence of all active
constraints, or full-dimensional feasible set is required. The method computes
each true maximal piece rather than enumerating auxiliary bases.

The complete Lasso fitted-value path is an immediate application, even when
the design is rank deficient. With full column rank, this also gives the unique
coefficient path. Exponential examples of the number of Lasso path pieces are
classical, so dependence on the actual output size is necessary.

Each piece has short endpoint KKT certificates whose interpolation certifies
the entire continuum. A complete general-path certificate also includes the
usual LP certificates for the feasible parameter interval. The supplied four
examples are feasible throughout their requested intervals; the separate
checker verifies coverage of those complete intervals directly.

DEPENDENCIES AND REPRODUCTION
============================

Python 3.10 or later is sufficient for the scripts. The delivered runs used
Python 3.12.16 and SymPy 1.14.0. The return-probability checker uses only the
standard library; the QP programs require SymPy.

  python3 -m pip install -r requirements.txt
  python3 build.py --checks-only

To rebuild the PDFs, install a working pdfLaTeX distribution (TeX Live or
MiKTeX), including amsmath, amssymb, amsthm, mathtools, geometry, lmodern,
microtype, booktabs, array, enumitem, xcolor, hyperref, and fancyhdr. Then run

  python3 build.py --pdf-only

To run both steps, use

  python3 build.py

The build invokes pdfLaTeX twice per paper, refuses unresolved references or
overfull boxes, and keeps temporary build products outside the package.
The usual TEXMF/TEXFORMATS/TEXFONTMAPS environment settings are inherited if
your local TeX installation requires them. No shell escape is needed.

The reference programs deliberately use elementary matrix multiplication,
direct convolution, and an exponential KKT-support QP oracle on small examples.
They check the new identities and continuation formulas. They are NOT fast
implementations of the imported asymptotic algorithms. The independent
certificate checker makes no LP or QP calls.

CONTENTS
========

papers/*.tex, papers/*.pdf        Complete proofs and compiled papers
code/verify_return_probabilities.py
                                Exact group/Fourier/reduction checks
code/verify_quadratic_paths.py    Exact path generation with small-instance oracle
code/check_path_certificates.py  Solver-free certificate verification
checks/*.json                    Exact saved results and certificates
checks/summary.txt               Verification scope and results
build.py                         Rebuild and check entry point
requirements.txt                 Python dependency version
sources.json                     Pinned source paths, roles, and retrieval hashes
proof_review.txt                 Review issues addressed and limits
SHA256SUMS.txt                    SHA-256 hashes of distributed package files

PDFs can differ bytewise after rebuilding because of timestamps and TeX
versions. SHA256SUMS.txt describes the files as distributed, not future rebuilds.

SOURCES, NOVELTY, AND PROOF STATUS
================================

The requested repository was inspected at commit
f3da832e0404a3b6837e250fd8da5c72b7e2627b, including its web subdirectory.
The relevant upstream OpenAI mathematics snapshot is
3344da59991ed94f9ba711217b29c1d760badfa6. The principal accepted inputs are
family 379.6 (matrix multiplication) and family 380.1 (LP and convex QP).
Exact pinned links appear in both papers and sources.json.

The repository already contains a group-algebra asymptotic-sum formula and
a scalar lower-bound technique using third derivatives. Those are explicitly
credited. The main contribution here is the explicit scalar return theorem
with all its simultaneous promises and a matching exponent. Parametric-QP
affine structure and sensitivity theory are also credited as classical; the
companion deduction concerns dimension-only delay per actual unperturbed
primal piece and the explicit continuation certificate.

No identical formulation was located in the inspected theorem catalog or the
targeted primary literature searches. This is a bounded novelty assessment,
not certification of worldwide priority. The source theorems are accepted
as requested by the user. The new deductions have complete written proofs,
independent AI proof reviews, and finite exact checks. No formal proof-assistant
verification or external human peer review is claimed.

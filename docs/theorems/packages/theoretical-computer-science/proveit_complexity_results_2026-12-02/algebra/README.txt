MULTIPLICATION AND INVERSION BEYOND THE SEMISIMPLE QUOTIENT
Research package for Vladimir Reshetnikov / ProveIt
2 December 2026

MAIN FILE
  paper.pdf
  LaTeX sources: paper.tex and inversion.tex

MAIN RESULTS
  In the stated formal arithmetic model, and accepting the supplied
  catalogue's exact rectangular matrix law and asymptotic sum formula:

  1. Every split square-zero algebra A=S semidirect J, J^2=0, has a complete
     multiplication and inversion complexity profile B(A), given by two
     one-dimensional spectral optimizations and the semisimple quantity Q.

  2. B(A) <= asymptotic_rank(A) <= 3 B(A), and both multiplication and
     inversion have arithmetic complexity B(A) D^{o(1)}, D=dim A.

  3. For q=log_D Q, the sharp worst-case exponent is

       Psi(q) = 1 + 4 q^2 / (9(9-4q)),  0 <= q <= 9/8.

     In particular Q <= D permits and sometimes requires exponent 49/45.

  4. The explicit witness consists of matrices [[a,X],[0,c I_r]],
     with p=n^4, r=n^5, a of size p by p, and X of size p by r.
     Its structural dimension is n^9+n^8+1 and its quotient rank is n^9+1.
     Its multiplication and inversion exponent is 49/45 in that dimension.

  5. Repeated-dimension rectangular batches have an exact one-variable
     asymptotic rank formula, a sharp sqrt(log N) amortization law, and
     optimal O(sqrt(L/epsilon)) universal spectral grids.

SCOPE
  The structural coordinates and decomposition are supplied.
  The number of blocks and all module multiplicities may grow.
  Results hold over each fixed field, including characteristic two.
  Inversion is a formal rational-map circuit task on a dense regular
  domain; a single program defined at every unit is not asserted.
  The imported asymptotic theorems are assumptions in this package.
  The new deductions have detailed human-readable proofs and independent
  agent proof review. They have not been compiled in Lean or independently
  refereed. Historical global priority is not established.

CONTENTS
  paper.tex, inversion.tex, paper.pdf       Complete paper and sources
  code/verify.py                           Symbolic and finite checks;
                                          elementary reference operations
  code/profile.py                          Numerical spectral profiler and
                                          exact rational example exponents
  code/make_figures.py                     Recreates publication figures
  figures/frontier.pdf, .png, .csv          Exact frontier plot/data
  figures/batch_profiles.pdf, .png         Spectral concentration illustration
  verification/results.json               Successful verification receipt
  verification/profile_examples.json      Profiler examples
  PROVENANCE.json                          Pinned sources and content hashes
  PROOF_REVIEW.txt                         Review scope and resolved issues
  FORMALIZATION_PLAN.txt                   A plan, not compiled Lean code
  example.json                            A 769-dimensional finite example
  Makefile, requirements.txt               Reproduction support
  SHA256SUMS.txt                           Archive-content checksums

REPRODUCE
  python3 -m pip install -r requirements.txt
  python3 code/verify.py --output verification/results.json
  python3 code/profile.py --output verification/profile_examples.json
  python3 code/profile.py --input example.json --epsilon 0.001
  python3 code/make_figures.py

  With a complete LaTeX installation:
    latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

  Or with Tectonic and its standard bundle:
    tectonic paper.tex

  "make all" uses Tectonic; "make latexmk" uses a complete LaTeX distribution. The delivered PDF was compiled from these sources.

WHAT THE CODE DOES
  verify.py checks scalar identities, algebra laws, the batched reduction,
  the inverse formula, and Jordan-tensor restrictions. Its reference matrix
  multiplication is elementary. It does not implement near-optimal matrix
  multiplication algorithms or verify the imported asymptotic premises.

  profile.py uses binary floating point for its numerical evaluations.
  Its mesh-error estimate is the mathematical discretization bound assuming
  exact real arithmetic; floating-point rounding is not certified.
  Its named monomial examples use fractions for exact rational exponents.

  Neither profiler nor figures are a substitute for the paper's proofs.

SOURCE SNAPSHOT
  VladimirReshetnikov/ProveIt:
    e5cf580f3f474a983f3c1122c8a5af9cac276b42
  Upstream OpenAI snapshot named by its web catalogue:
    3344da59991ed94f9ba711217b29c1d760badfa6

  Relevant earlier packages:
    asymptotic_sum_formula
    heterogeneous_matrix_batches
  Relevant web family:
    379.6, The matrix multiplication exponent is nine fourths

  Riffelmacher (1983) is credited for earlier work relating square-zero
  algebra multiplication to matrix multiplication. The new claims concern
  the sharp spectral profile, frontier, inversion extension, and
  one-dimensional batching law.

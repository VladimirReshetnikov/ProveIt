PROVED EXTENSIONS: MULTIQUADRATIC RANKS AND BIASED QUANTUM RECOMBINATION
Research prepared for Vladimir Reshetnikov, 1 December 2026
=====================================================================

This archive contains two complete proof manuscripts, their LaTeX sources,
compiled PDFs, exact and numerical verification programs, recorded results,
figure data, and a reproducibility driver. The repository claims specified
in the research request are accepted as hypotheses. The arithmetic paper
uses those accepted inputs; the quantum paper also supplies an independent
proof of its inherited finite-dimensional starting identity.

START HERE
----------

1. rank_spectrum/rank_spectrum.pdf (10 pages)
   A two-scale law for elliptic ranks across multiquadratic subfields.
   Exact subfield censuses, a complete total-rank spectrum, and simultaneous
   arithmetic realization.

2. biased_recombination/paper.pdf (12 pages)
   Three entropy scales in biased quantum recombination.
   Exact contraction, three Gaussian transition windows, and the crossover
   from balanced to biased donors.

The matching .tex files contain the complete manuscripts. Their bibliographies
are included in the .tex sources, so no separate BibTeX database is required.

SOURCES.json records pinned repository snapshots and the logical dependency
boundary. VALIDATION.txt records the executed checks and their scope.
MANIFEST.sha256 permits integrity checks of every payload file in the archive.

RESULT 1: EXACT MULTIQUADRATIC RANK SPECTRUM AND SUBFIELD CENSUS
-------------------------------------------------------------

Let K/Q be totally real multiquadratic of degree D=2^r. Suppose every
quadratic-character constituent E^(d_x)/Q has both analytic and algebraic
rank q(x) in {0,1}. The accepted ProveIt classification states exactly that
the permissible Boolean patterns have the form q=Q+ABC, where deg Q<=2
and A,B,C are homogeneous linear forms on F_2^r.

For r>=3, we prove that the complete set of biases D-2 rank E(K) is

  {0}
    union {+/-2^e : floor(r/2)<=e<=r}
    union {+/-3*2^e : floor(r/2)<=e<=r-2}.

Thus there are exactly 4 ceil(r/2)+1 total ranks. For either fixed base
rank c in {0,1}, precisely one of the two extreme ranks is excluded;
all interior ranks remain attainable. The accepted source supplies one
curve E_(r,c) realizing all these values in infinitely many collectively
linearly disjoint totally real extensions, with full BSD over all subfields.
For r=1,2 every integer weight 0,...,2^r occurs. Dimension zero is trivial.

This completely answers the exact-weight follow-up question (ii) explicitly
posed in the final section of the pinned ProveIt multiquadratic-rank package.

The more detailed result counts the absolute deviations

                    |2 rank E(F) - rank E(K)|

over all D-1 index-two subfields F of K. There are at most two nonzero
sizes; if both occur, their ratio is 2 or 3. An explicit table gives every
multiplicity from intrinsic binary-linear-algebra invariants s,k,t. The
proof also explains how to compute the compact census in O(r^3) operations
once the Boolean coefficients are supplied. It does not claim to test the
arithmetic minimal-rank hypothesis in polynomial time.

For example, at D=64 the possible total ranks are exactly

  0, 8, 16, 20, 24, 28, 32, 36, 40, 44, 48, 56, 64.

A particular six-variable pattern gives a rank-zero rational curve whose
rank over K is 28. Among the 63 degree-32 subfields, its rank is 12 on
exactly 35 and 16 on exactly 28. These are signed rank counts, derived
explicitly in the manuscript. The general census theorem concerns absolute
deviations, not an unspecified signed distribution.

The proof reduces q to one of four cubic cores, tensors their transforms
with quadratic pairs, and translates Walsh coefficients into subfield
ranks. The four-core Boolean classification is classical, and is credited
to Braeken, Borissov, Nikova, and Preneel, with related work of Carlet and
Charpin. The proposed research contribution is the arithmetic formulation,
intrinsic census, complete rank list, and sharp realization under the
accepted arithmetic inputs. This is not a claim of inventing those normal
forms or settling a previously established prominent conjecture.

RESULT 2: THREE ENTROPY SCALES AND A VANISHING-BIAS CROSSOVER
----------------------------------------------------------

Consider n quantum subsystems. Independently at each site, choose one of
m independent copies of the joint input according to positive probabilities
p=(p_1,...,p_m). Repeat this recombination t times. The metric is total
correlation TC(rho)=sum_i S(rho_i)-S(rho), and eta_(n,t) is the largest
possible output-to-input TC ratio, over arbitrary finite-dimensional input
states with local dimension at least two and positive initial TC.

The inherited exact identity, reproved in the manuscript, is

  eta_(n,t) = (n-K_(n,t))/(n-1),
  K_(n,t)  = sum_[v in {1,...,m}^t] [1-(1-w_v)^n],
  w_v      = product_s p_(v_s).

For fixed nonuniform p, put H=E_p[-log p_J] and V=Var_p[-log p_J]. We prove

  eta_(n, floor(log n/H + z sqrt(V log n/H^3))) --> Phi(-z),

with a uniform O(t^(-1/2)) finite-time approximation and an O(1) remainder
in the corresponding fixed-quantile mixing-time expansion. Uniform donors
instead have a bounded-width profile that retains an integer-time phase.

Two further Gaussian windows describe the normalized support and collision
tails. Their centers use the mean surprisal under the uniform donor law
and the squared-probability donor law, respectively. They are not additional
transitions of eta between zero and one. The paper proves all five
logarithmic regimes, exact exterior equivalents, and the constants at the
two outer transition centers. It avoids unjustified nonlattice prefactors.

The near-uniform result gives an explicit continuous interpolation. Along
any sequence of integer system sizes for which

  p^(n) --> (1/m,...,1/m),
  log n - t_n log m --> a,
  t_n Var_p^(n)(-log p_J^(n)) --> v,

the exact entropy ratio tends to

  F(a,v) = E f(exp(a+v/2+sqrt(v) Z)),
  f(x) = 1-(1-exp(-x))/x,                 Z~N(0,1).

An exact identity then yields

  partial_v F(a,v) = (1/2) E[X exp(-X)] > 0,
  X=exp(a+v/2+sqrt(v)Z).

This quantifies the strict increase in retained entropy caused by accumulated
donor bias at every fixed balanced-time phase. For binary donors, the critical
bias scale is 1/sqrt(log n). The paper proves the transfer principle behind
these limits, including applicability to time-varying independent donor
schedules, and constructs one family of rare-common-bit states witnessing
the complete logarithmic-time picture.

The witnesses have very small initial correlations. The conclusions concern
the universal entropy contraction ratio. They do not assert a total-variation
cutoff under fixed, nondegenerate one-site marginals.

WHAT THE NOVELTY ASSESSMENT DOES AND DOES NOT SAY
-----------------------------------------------

The task asked for novel significant breakthroughs. The manuscripts provide
complete written proofs of precise extensions, including a complete answer
to a question explicitly posed by the supplied source. A targeted literature
search is not a proof of worldwide novelty or significance.

Important classical antecedents are documented rather than presented as new:

* the Boolean cubic normal forms and their Walsh spectra;
* sharp one-step recombination entropy inequalities;
* classical recombination cutoff results;
* size-biased Gaussian entropic cutoff mechanisms;
* expected trie-prefix counts and their saturation/saddle transitions.

In particular, the scalar occupancy function in the quantum paper already
occurs in trie theory. The proposed extension is its exact universal quantum
entropy formulation with all three windows and the vanishing-bias profile
and derivative. The source boundary and literature comparison are part of
both manuscripts; a separate quantum novelty_audit.txt is also included.

No claim of peer review, worldwide priority certification, complete Lean
formalization, or computation of elliptic-curve BSD invariants is made.

REPRODUCTION
------------

Requirements:

* Python 3.10 or newer, with NumPy, SciPy, Matplotlib, and SymPy.
  See requirements.txt for minimum versions.
* A working pdfLaTeX installation with the standard AMS, Latin Modern,
  geometry, hyperref, microtype, booktabs, mathtools, graphicx, and xcolor
  packages. A normal full TeX Live installation provides these.

From the extracted archive root:

  python3 reproduce.py --verify
  python3 reproduce.py --figures
  python3 reproduce.py --pdf

Running reproduce.py without those three switches performs all three steps.
Existing verification outputs and PDFs are replaced with the reproduced
versions. Compiler outputs go into a build subdirectory of each manuscript.
The supplied PDFs and figures require no compilation to read.

Equivalent individual verification commands are:

  python3 rank_spectrum/code/verify_spectrum.py
  python3 rank_spectrum/code/audit_walsh.py
  python3 biased_recombination/code/verify.py
  python3 biased_recombination/code/make_figures.py

The independent Walsh audit prints JSON to stdout. The top-level driver
records that JSON beside the other rank verification results.

The exhaustive rank check deliberately stops at r=6. It covers every
quadratic perturbation by enumerating homogeneous quadratic coefficients
and accounting for all affine parts through Walsh frequency shifts and
global signs. The arbitrary-dimension proof does not depend on the test
range. The independent seeded audit additionally checks 1,240 cases in
dimensions 3 through 12.

The quantum checks use exact fractions for small instances and stable
binomial-type summation for numerical comparisons. The three plots show
derived exact or limiting formulas. CSV files retain their plotted values.
The apparent convergence rates on those plotted grids are observations,
not additional rigorous bounds.

Optional TeX configuration:
  reproduce.py accepts --pdflatex-format /absolute/path/pdflatex.fmt and
  --explicit-font-maps for a custom installation whose default format or
  font map is unavailable. They are unnecessary on an ordinary TeX setup.

REPOSITORY ROLES
----------------

ProveIt supplies the immediate rank-pattern theorem and quantum starting
identity. The OpenAI collection supplies the accepted Goldfeld-density and
low-corank full-BSD results used upstream in the rank realization theorem.
The AxiomMath result adds its stated zero-free property for the totally real
realizing fields; it is not needed to prove the census. Anthropic's catalogue
was surveyed for research directions and is not a logical dependency of
the two selected results. Exact snapshots and URLs appear in SOURCES.json.

The mathematical proofs and computation code are complete in this archive.
The external source repositories are referenced, not copied wholesale.

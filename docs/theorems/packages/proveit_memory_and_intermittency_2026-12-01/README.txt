MEMORY SCALES AND COLLISION INTERMITTENCY
Two research notes developed from the ProveIt theorem collection
Prepared for Vladimir Reshetnikov -- 1 December 2026

START HERE

Read overview.pdf for a guided account of the results and their relationship
to the source collection. The complete statements, hypotheses, and proofs
are in the two papers. All three documents include editable LaTeX sources.

1. papers/noise_hierarchy.pdf
   Source: papers/noise_hierarchy.tex
   Title: A hierarchy of noise scales for minimally sensitive graph and
   hypergraph properties.

2. papers/intermittency_collision.pdf
   Source: papers/intermittency_collision.tex
   Title: A saturation transition for arithmetic collisions.

These notes present specific candidate research contributions with full
mathematical proofs. Their historical novelty has been assessed against the
inspected catalog and a targeted literature search, not certified by an
exhaustive priority review. They do not claim to settle a separately
identified famous conjecture. The source results are accepted as requested
by the user; the exact dependencies are identified below and in the papers.

THE FIRST PAPER: A HIERARCHY OF MEMORY SCALES

Fix r >= 2. Consider a vertex-invariant Boolean property of a Bernoulli-p
random r-uniform hypergraph, with p bounded away from 0 and 1, variance
bounded below, and total pivotal influence at most a constant times
(log n)^(r/(r-1)). The paper proves that almost all of its normalized Fourier
spectral mass has no nonisolated vertex of degree below c log n. With
arbitrarily high fixed probability, its spectral support is dense on
Theta((log n)^(1/(r-1))) vertices.

For each j = 1,...,r, refresh every hyperedge containing a selected j-set,
using independent Poisson clocks normalized so each individual hyperedge
refreshes at rate one. The sharp memory-loss scale is

    (log n)^(-j/(r-1)).

For ordinary graphs, this distinguishes vertex-star noise at scale
1/log n from independent-edge noise at scale 1/(log n)^2, even though a
single edge has the same transition law in the two processes. The paper
also proves finite-size covariance inequalities, the complete mixed-noise
classification, integrated correlation scales, and explicit limiting
profiles for clique presence and clique parity.

The scales are universal within the stated class. The complete covariance
profile is not universal, and the theorem does not assert convergence to
one deterministic spectral shape. The hypotheses include nonmonotone
properties and do not require p to be a median threshold.

THE SECOND PAPER: COLLISIONS, SATURATION, AND PARETO TAILS

Let independent finite-valued digits be assigned to the pieces of a uniform
stick-breaking partition. Fix the partition before drawing the digits,
and let F_U(t) be the conditional probability that two independent samples
are within exp(-t). If a is the probability that two digits agree, the
paper proves the exact environment moment spectrum

    -lim (1/t) log E[F_U(t)^q] = min(q, 1-a^q),     q > 0.

When a < exp(-1), the measure has an L2 density. For its random energy
Z = ||f_U||_2^2, let kappa in (0,1) solve 1-kappa = a^kappa. Then

    P(Z > z) ~ C z^(-kappa),     0 < C < infinity,
    E[Z^q] < infinity exactly for 0 < q < kappa,
    E[F_U(t)^kappa] is comparable to t exp(-kappa t).

The paper gives an explicit expectation formula and bounds for C, not a
numerical evaluation of this constant. Below the transition it also proves
E[F_U(t)^q] ~ 2^q E[Z^q] exp(-qt). A complete large-deviation principle
describes the observed conditional collision exponent; its rate joins a
Poisson branch to a linear branch.

The accepted Poisson--Dirichlet theorem for prime predecessors transfers
these conclusions to near coincidences between products of divisors of
p-1. For products of k divisors, a_k = binomial(2k,k)/4^k. The density regime
begins at k=3, a threshold already present in the source collection. The
new conclusions concern the complete collision spectrum, the distribution
of its random L2 coefficient, the critical logarithmic factor, and the
deviation law. For k=3, kappa is approximately 0.2667595061.

Every arithmetic limit takes the prime cutoff to infinity before taking
the collision radius to zero. No uniform estimate for a radius depending
on the prime cutoff is asserted.

SOURCE SNAPSHOTS AND DEPENDENCIES

ProveIt snapshot:
  6e4c1b0ad349b87f47aef34b7dc7f0c490c9a523
  https://github.com/VladimirReshetnikov/ProveIt/tree/6e4c1b0ad349b87f47aef34b7dc7f0c490c9a523/docs/theorems

The catalog at this snapshot lists 122 research packages and 833 statements.
The web subdirectory was inspected, and its links were followed to the
original OpenAI manuscript families, using snapshot
3344da59991ed94f9ba711217b29c1d760badfa6.

The noise paper uses the vertex-block Fourier estimate from OpenAI family
186 and supplies its derivation before proving the new consequences.
The collision paper builds on the ProveIt divisor-relation, sharp density,
and renewal packets. Its probability theorems have direct proofs; its
arithmetic interpretation accepts the prime-predecessor Poisson--Dirichlet
theorem from OpenAI family 011 and the stated random-measure transfer.
Classical tools, including dependency-graph Poisson approximation and
Goldie's implicit renewal theorem, are cited and their applicable
hypotheses checked. Full reference URLs appear in the papers.

ARTIFACTS

  overview.tex / overview.pdf
      Guide to the two papers and their main results.

  papers/*.tex / papers/*.pdf
      Complete mathematical statements, proofs, and bibliographies.

  code/verify_noise.py
      Exhaustive finite Fourier, influence, block-generator, and ordering
      checks; generates the finite noise comparison figure.

  code/verify_intermittency.py
      Exact combinatorial identities and numerical formula checks;
      generates the constant table and collision phase diagram.

  results/noise_checks.json
  results/intermittency_checks.json
  results/divisor_constants.csv
      Machine-readable check outputs and constants for k=1,...,20.

  figures/finite_noise_comparison.pdf / .png
  figures/intermittency_phase_diagram.pdf / .png
      Standalone scientific figures. The finite noise plot illustrates
      exactly enumerated small examples, not an asymptotic simulation.

  provenance/validation_report.txt
      Proof-review scope, actual verification counts and discrepancies,
      assumptions, limits, and final document checks recorded at assembly.

  build.py / requirements.txt
      Rebuild entry point and Python dependencies.

REBUILD

Run the following commands from the extracted archive directory in an
environment with Python 3 and the dependencies in requirements.txt:

    python -m pip install -r requirements.txt
    python build.py --checks-only

The checks regenerate the JSON/CSV outputs and both figures. No network
access, random sampling, private credentials, or external data download is
needed after the dependencies are installed.

For the complete rebuild, also provide a working LaTeX installation with
pdflatex and the packages used by the sources, then run:

    python build.py

This reruns the checks and builds the overview and both papers. The build
script is the authoritative description of the exact build commands.

VALIDATION BOUNDARY

The mathematical results are supported by the proofs in the papers and
independent proof-reading during this AI-assisted work. The code checks
finite identities and numerical consistency; it does not prove the
asymptotic theorems, the imported number-theoretic input, or historical
novelty. No Lean, Coq, Isabelle, or other proof-assistant formalization is
included. See provenance/validation_report.txt for the complete account.


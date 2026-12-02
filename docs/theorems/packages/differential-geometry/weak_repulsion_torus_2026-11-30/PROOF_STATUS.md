# Proof status and precise dependency boundary

## Proved in the manuscript

1. Smooth local critical branches jointly in volume and nonlocal coupling,
   using a normal-graph Banach implicit function theorem with an explicit
   fixed-domain Poisson operator and a translation gauge.
2. Exhaustiveness of those branches among all finite-perimeter global
   minimizers for sufficiently small coupling, uniformly on every fixed
   compact volume interval away from zero and full volume.
3. Exactly two transverse, smooth coexistence curves between the three
   morphology branches; complete classification on either side and at ties.
4. Exact formulas for the ball, coordinate cylinder, and slab interaction
   energies, and the two coexistence derivatives.
5. Strict opposite signs of those derivatives, with executable integer
   interval certificates; hence contraction of the tube interval.
6. Noncriticality of every embedded exact ball/circular coordinate tube
   with radius below one half at positive coupling; nonzero first shape
   response and negative second-order relaxation on the stable branches.
7. Exact persistence of the flat slab branch.
8. An independent general first-order selection law at a finite collection
   of smooth isoperimetric minimizer orbits, proved by strict BV convergence
   and a volume-correcting flow.

## Imported mathematical inputs

- Complete isoperimetric profile **and equality classification** on the
  unit cubic three-torus: OpenAI/math family 354, manuscript Theorem 1.1,
  pinned commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
  Accepted under the user's express instruction; not independently rebuilt.
- Uniform quantitative L1 local minimality near a strictly stable critical
  set: Cristoferi, Proposition 4.3, based on Acerbi–Fusco–Morini's second
  variation theorem. The manuscript states the exact form used and accounts
  for the factor-four normalization in those papers.
- Standard analytic foundations: finite-perimeter compactness and area
  formula, elliptic regularity/invertibility, Fourier theory, harmonic
  mean values, and the Banach implicit function theorem. Their relevant
  applications and hypotheses are spelled out in the proof.

## Computation actually checked

- The standard-library certificate was executed successfully and its integer
  interval arithmetic, finite-series remainders, and lattice tails were
  reviewed independently.
- Direct Fourier sums of all four crossing energies agree with the exact
  formulas within the supplied mathematical tail bounds and stated
  floating-point diagnostic allowance.
- The LaTeX source was compiled to PDF; cross-references, citations, and
  page layout were checked.
- The ZIP contents and per-file SHA-256 manifest were verified.

## Not claimed

- A complete Lean, Rocq, or other proof-assistant formalization of the new
  theorem. The numerical certificate is an exact arithmetic program, not
  a proof-assistant verification of the analysis.
- An explicit numerical small-coupling threshold or an error constant for
  the transition expansions at a given positive coupling.
- A single uniform coupling threshold as occupied volume tends to zero.
- A classification at arbitrary coupling or optimized variable cell size.
- Numerical evaluation of the second-order transition coefficient, although
  the manuscript gives a rigorous formula for it.
- Historical priority established by an exhaustive literature review, or a
  guarantee that the theorem will be considered a major breakthrough.

The research direction is geometric variational analysis and contains no
noncomputable thermal-equilibrium construction.


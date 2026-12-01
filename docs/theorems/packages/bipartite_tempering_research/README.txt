UNIFORM ENTROPY BARRIERS FOR GRAPH-PATTERN PENALTIES
A bipartite first-order transition that survives replica exchange
Research note — November 30, 2026

START HERE
==========
Read article.pdf for the full statement, proofs, prior-work comparison,
assumptions, and limitations. article.tex is the main source and includes
finite_and_discussion.tex. Both are needed to rebuild the manuscript.

This is a proposed research extension derived from an accepted source result.
The proofs are supplied in ordinary mathematical form. Research priority and
"breakthrough" status are not independently certified. No compiled Lean proof
of the new results is included.

MAIN RESULTS
============
For every finite simple graph H, every symmetric measurable W:[0,1]^2->[0,1]
of mean 0<p<=1/2, and ordinary homomorphism density t(H,W), the paper proves

    (p^e(H) - t(H,W))_+ <= ||W-p||_2^3 / (1-p)^3.

The coefficient is independent of the size of H. Half the integrated binary
relative entropy D_p(W) therefore satisfies

    D_p(W) >= (1-p)^2 (p^e(H) - t(H,W))_+^(2/3).

OpenAI family 161 supplies, under the stated premise that its claim is correct,
a strict Sidorenko violation for a connected bipartite H with 35 vertices and
66 edges. Scaling the finite witness gives a fixed rational p in (0,1/2).
The inequality above then proves a first-order transition in the exact-edge
graph model with law proportional to exp(-beta*n^2*t(H,G)). At the critical
parameter beta_c there is a nonconstant variational maximizer with deficit
at least (1-p)^6/beta_c^3. The uniform graphon remains strictly locally stable.

For arbitrary finite lists of ordinary pattern penalties, allowed to vary
with n and replica without any bound on their number or size, nonnegative
coefficients of total strength at most a fixed B, and one fixed
positive-pressure target, the paper proves the uniform barrier

    b_B = 4(1-p)^6/(27 B^2) >= 1/(432 B^2).

Any stationary product-law sampler with exp(o(n^2)) replicas, arbitrary replica
permutations, and a uniform o(n^2) edge-edit bound per replica per transition
has worst-case mixing time satisfying

    liminf log(t_mix(1/4))/n^2 >= b_B.

The growing-pattern extension uses a universal deficit q(W), the supremum
of positive deficits over all finite simple graphs, and the bound

    sup_H |t(H,W)-p^e(H)| <= p^K + 4K ||W-p||_cut    (every K>=1).

Large patterns have positive deficits at most p^e(H), so q is a uniform
limit of finite maxima. This makes the same entropy barrier and probability
estimates uniform over all auxiliary lists. The basin itself has a finite
description with cutoff depending only on p and B.

Reversibility is not required. A related simulated-tempering result is proved.
For one supercritical target chain, the actual uniform G(n,N_n) initial law
also remains trapped through exp(gamma*n^2) steps whenever gamma<b_B.

WHAT IS AND IS NOT CLAIMED
=========================
The main new candidates are the size-independent weighted inequality and its
bipartite, multi-interaction sampling consequences, including arbitrary
n-dependent auxiliary motif families. The cubic expansion,
2/3 entropy exponent, graph phase-transition framework, and tempering
bottleneck mechanism have predecessors, explicitly cited in the paper.

The source's numerical witness host, the resulting numerical p, beta_c,
optimizing structured phase, and practical finite-n crossover are not
computed. The source input is accepted as requested, not re-proved here.
Its comparator file has a sorry stub; a statement alone is not treated as a
checked formal proof. The repository's separate scope report is quoted only
as a report of its claimed formalization.

The mixing theorem requires fixed density p, one fixed supercritical target,
a fixed finite coefficient budget B, nonnegative coefficients, ordinary
(non-induced) homomorphism statistics, the stated exact stationary laws,
and the stated update restriction. It is not a hardness theorem for every
sampling algorithm, every interpolation family, or unrestricted nonlocal
moves. The auxiliary finite pattern lists may vary arbitrarily with n and
replica, with no uniform size or number bound. Variational coexistence is not
a proof that both phases have positive
limiting probability at the critical point.

CONTENTS
========
article.pdf
    Compiled research manuscript with full proofs and bibliography.
article.tex
finite_and_discussion.tex
    Complete manuscript sources.
code/verify.py
    Python 3.10+ standard-library exact-arithmetic checks.
code/make_figure.py
    NumPy/Matplotlib source for the scalar analytic envelope figure.
data/H.json
    All 22 triples defining the source's 35-vertex bipartite incidence graph.
figures/barrier_envelope.pdf
figures/barrier_envelope.svg
figures/barrier_envelope.png
    Vector and raster figure outputs. These plot a proved upper bound,
    not numerical simulation data.
sources/source_manifest.json
    Pinned source revision, source paths and blob identifiers, dependencies,
    and closely related literature.
verification/verification.log
verification/verification_report.json
    Recorded exact finite checks, including all scope limitations.
verification/mathematical_review.txt
    Proof audit checklist and the statement repairs made during review.
verification/build_and_render.txt
    Build environment and final layout/compilation checks.
Makefile
requirements-figures.txt
    Optional build conveniences.
SHA256SUMS
    SHA-256 digests for the archive's other regular files.

REBUILD
=======
A normal TeX Live installation with the standard AMS, Latin Modern, geometry,
microtype, graphicx, fancyhdr, enumitem, booktabs, xurl, and hyperref packages
is sufficient. The included PDF figure means NumPy/Matplotlib are not needed
merely to rebuild the paper.

From the extracted archive directory:

    python3 code/verify.py
    pdflatex -interaction=nonstopmode -halt-on-error article.tex
    pdflatex -interaction=nonstopmode -halt-on-error article.tex

Or use:

    make verify
    make pdf

Optional figure regeneration:

    python3 -m pip install -r requirements-figures.txt
    python3 code/make_figure.py

The supplied figure was generated with Python 3.12.14, NumPy 2.3.5, and
Matplotlib 3.10.8. The verifier uses exact integer and rational arithmetic
for pass/fail assertions and has no third-party dependencies.

RECORDED FINITE CHECKS
=====================
- Source graph: 35 vertices, 66 edges, bipartition 13+22, connected, girth 4.
- 400 rational kernels x 73 small patterns = 29,200 cubic-inequality cases.
- 1,529 positive-deficit cases, all passing the exact squared inequality.
- 66 direct-versus-reduced incidence-density checks.
- 5 full source-pattern evaluations on two-type kernels, 4 with an additional
  independent closed-form check.
- Exact barrier polynomial factorization and 16 rational substitutions.

These checks do not certify the source counterexample, continuum theorem,
large-deviation principle, infinite-size mixing result, or research novelty.
The full arguments for the new theorems are in the manuscript.

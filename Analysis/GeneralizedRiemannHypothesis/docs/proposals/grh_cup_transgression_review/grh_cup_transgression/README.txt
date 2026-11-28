A quotient-valued transgression refactoring of the local cup-product argument
============================================================================

SOURCE SNAPSHOT
VladimirReshetnikov/ProveIt
065d677592940df3a48762d427d3efa6bd3acdef
Analysis/GeneralizedRiemannHypothesis/Lean/grh
Review date: 28 November 2026

READ FIRST
report.pdf is the full analysis; report.tex is its editable source.

This archive supplies a new local structural refactoring relative to the
reviewed proposal corpus. It does not establish a significant net shortening
of the complete proof. The source already contains the Frobenius-correction
mechanism. The proposed improvement is a reusable quotient cup-homotopy,
explicit finite-path transport, and a single additive descent theorem.

The abstract theorem and its composition are checked in Lean 4.35.0. The
ProveIt period-ring quotient, topology, and crystalline adapters have not
been implemented. The complete ProveIt project was not rebuilt. No source
patch, net line saving, or build-time improvement is claimed.

The reviewed public scope is RH and Dirichlet GRH, including imprimitive
Dirichlet characters. It is not a statement about arbitrary automorphic or
Artin L-functions. Source signatures and a heuristic scan do not constitute
an independent kernel certification of the whole proof.

CONTENTS
- report.tex, report.pdf: complete mathematical report and source.
- lean/CupHomotopy.lean: cup homotopy, two edge laws, Frobenius equivariance.
- lean/PathTransport.lean: finite cochain transport and additive potentials.
- lean/CochainDescent.lean: correction and descent through fixed constants.
- lean/SafeCupDescent.lean: safe-edge certificates, four-move example, and
  complete composition theorem SafeCupDescent.descent_of_chain.
- checks/: exact free-bilinear and counterexample scripts, stdlib Python only.
- verify.py: Lean compiler and exact-check runner.
- verification/: actual check outputs, compiler/axiom logs, source hashes.
- audit/: detailed proposal exclusions, novelty and architecture reviews,
  source maps, immutable source hashes, and reproducible source audit.
- SHA256SUMS: artifact integrity manifest (excluding itself).

REPRODUCE THE ABSTRACT LEAN AND PYTHON CHECKS
Install/use Lean 4.35.0. The tested executable identifies commit
eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release.

From this archive's root directory, run:

  python3 verify.py --lean /absolute/path/to/lean

The default output directory is ./verification. Choose another output
directory if you want to preserve the delivered logs unchanged:

  python3 verify.py --lean /absolute/path/to/lean --output /tmp/cup-checks

There are no external Lean packages. The four modules import only Lean and
each other. The runner compiles in dependency order, uses a temporary module
directory, records printed theorem axioms, and rejects unexpected axioms or
compiler failures. Core Lean is still part of the trusted base. This is not
an independent replay of Lean's kernel by another checker.

The main theorem's printed axiom dependencies are:
  propext, Classical.choice, Quot.sound

Elapsed times in verification.json are observations from this standalone
run, not comparative performance results and not a GRH build-time claim.

REPRODUCE THE OPTIONAL PINNED SOURCE AUDIT
Given a checkout of the pinned ProveIt source, run:

  python3 audit/audit_sources.py --repo /path/to/ProveIt \
    --output /tmp/source_boundary_scan.json

The script uses only Python's standard library and read-only git commands.
It accepts the repository root or the Lean/grh directory. It reports
physical metrics, per-file SHA-256s, source provenance, a heuristic code-token
scan outside comments/strings, and the textual module import closure.
It neither compiles Lean nor checks elaborated proof terms or Mathlib.

REBUILD THE PDF
Use a TeX distribution with the standard packages named in report.tex:

  pdflatex -interaction=nonstopmode -halt-on-error report.tex
  pdflatex -interaction=nonstopmode -halt-on-error report.tex

THE PRECISE MATHEMATICAL CHANGE
Let B: U x V -> Q be an equivariant biadditive pairing and a,b cocycles.
For a^u(g)=a(g)+g*u-u and b^v(g)=b(g)+g*v-v, define
  H(u,v)(g) = B(a(g),g*v) - B(u,b^v(g)).
Then
  dH(g,h) = B(a(g),g*b(h)) - B(a^u(g),g*b^v(h)).

A safe horizontal edge contributes zero. A safe vertical edge contributes
  q_edge = B(u_fixed,v_old-v_new),
so H_end=H_start+dq for the sum q of edge potentials. For a path from
(phi*u,phi*v) to (u,v), (phi-1)H=-dq. If phi-1 is onto and its fixed subgroup
is the image of the constant coefficient module A, choose (phi-1)y=q;
then H+dy is fixed and descends to a primitive of the cup in A.

The application takes Q=M_m/smallPart(m) as an ADDITIVE quotient. The source
supplies an A_inf-submodule; general Witt(C-flat) scalar-linearity is not
available. The chart subgroup, Frobenius stability, exact sequence, local
vanishing near one, and prime-to-p restriction/corestriction still require
their source adapters. The exponent remains e1+e2+e3, with no path-length loss.

The report gives two counterexamples showing why endpoint safety and the
exact sequence do not alone eliminate the safe-path estimates. One even
has target killed by 2. They are generic algebraic examples, not statements
about the actual crystalline representations in ProveIt.

NO UNCOMPILED LEAN BLUEPRINT IS INCLUDED
All four delivered .lean files were compiled successfully. The source
integration plan is prose and is explicitly not an implemented patch.
No toolchain binaries, Mathlib cache, or full ProveIt copy is bundled.

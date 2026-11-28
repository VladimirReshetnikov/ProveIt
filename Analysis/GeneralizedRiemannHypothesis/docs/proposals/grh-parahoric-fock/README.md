# Two local simplifications in the theta-lift proof of Dirichlet GRH

Open **report.pdf** for the research note. Its editable master is **report.tex**, with three TeX inputs alongside it. The arithmetic proposal computes a local Hecke product from a return probability on projective space. The real-place proposal gives a single sequence of finite-rank contractions that approximates every Fock vector in each finite weighted moment.

## Reference revisions

The source under review is VladimirReshetnikov/ProveIt at 8a46c237166c8473d6dfac37fe998cd14fe3ff5e, under Analysis/GeneralizedRiemannHypothesis/Lean/grh. The Lean package tree is 70b3b0a63ede65b33ddde2bdb73fbad67784b494. Its toolchain is Lean 4.35.0 and its Mathlib revision is 56a005855ea17e0b0958f73ec801ae140b0a1679. The paper describes two substitutions in the proof credited by the source to Levent Alpöge with Claude.

The overlap audit includes the 15 proposal directories at the source pin and 30 representative historical directories. Follow-up revisions 6c90b6a0fe1b66d2bcba0545fff3f4599725ecf7 and 278f60792e25ec81f1dc21fdc6e4f87aac904ebf had 12 and 11 directories respectively. The one additional report in the follow-ups concerns the Green socle, ramified forms, and dyadic sections. The guide and targeted source files have the same Git objects at all three revisions.

## What the archive checks

| File | Statement or evidence |
| --- | --- |
| lean/ParahoricWalk.lean | Vector-valued two-subgroup walk determined by its mass and return weight. |
| lean/ProjectiveEnds.lean | Transitivity off the base, the chart of lines in the hyperplane stabilizer orbit, cardinalities, and the transpose bijection between the coordinate parabolics. |
| lean/FiniteGLWalk.lean | HeckeProjective.finiteGL_walk discharges the counting and transitivity assumptions for every finite field, every rank at least two, every characteristic-zero coefficient field and every module-valued function on the resulting projective space. |
| lean/CosetTransport.lean | The two orientations of the local double-coset representatives, the covering for the inverse operator, and quotient transport through a surjective homomorphism. |
| lean/FejerAlgebra.lean | The finite character-pair count and the geometric-sum identity used in the Fejér estimate. |
| checks/check_local_walk.py | Compares projective coefficients from the original coordinate representatives and a subgroup enumeration with the closed formula. The ten cases cover ranks one through four and include the nonprime field of order four. |
| checks/check_fock_modes.py | Compares the signed circle action against exact Gaussian monomial moments for all 75,257 selected cases. |
| checks/audit_local_walk.py | Checks Git blob hashes, line counts and external literal references to the 28 candidate helper names. |
| audit/ | Inventory of existing proposals, closest neighbours, subsequent snapshots and the source-use table. |
| verification/ | Outputs from the computations and independent Lean kernel replay. |

The mathematical argument identifies the source's local Hecke operators with the checked finite walk and proves weighted L¹ convergence. The project-specific representation adapter, the Fock analysis in Lean, and a rebuild of the resulting Main are future integration work. The 425 and 193 line counts refer to old source ranges. The four arithmetic prototype modules themselves have 397 physical lines. A completed integration is needed to measure net code savings or build-time changes.

## Reproduce

Run these commands from the extracted directory. Both require Python 3 and only the standard library.

    python3 checks/check_local_walk.py
    python3 checks/check_fock_modes.py

For the source audit, pass the exact src directory of the pinned project.

    python3 checks/audit_local_walk.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src

For Lean, use a project with the pinned Mathlib dependencies built or cached, such as the pinned ProveIt Lean/grh directory after running lake exe cache get. With lake and leanchecker from Lean 4.35.0 available, run the following from that Lake project. The script compiles the five files in dependency order in a temporary directory and replays each with leanchecker. An optional first argument adds one directory of prebuilt dependencies to the module search path.

    bash /path/to/extracted/archive/checks/check_lean.sh

Build the paper from the extracted directory with a standard TeX Live installation.

    pdflatex -interaction=nonstopmode -halt-on-error report.tex
    pdflatex -interaction=nonstopmode -halt-on-error report.tex

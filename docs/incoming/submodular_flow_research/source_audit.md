# Source and dependency audit

## Consulted via GitHub
- [anthropics/formal-math README](https://github.com/anthropics/formal-math/blob/main/README.md), blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`: source survey only.
- [openai/math README](https://github.com/openai/math/blob/main/README.md), blob `9dc39b832c0b6d9416c18a9c8d396bcda80ce351`: source survey; distinguishes manuscript claims from formalized results.
- [openai/math CONTENTS](https://github.com/openai/math/blob/main/CONTENTS.md), blob `7d4a8770643439016a70f23a4524d0ebacc78900`: family catalogue; selected family 114 (also inspected neighboring families 113, 115, 120, 131).
- [Family 114 binary-capacity source statement](https://github.com/openai/math/blob/main/preprints/An-FPRAS-for-Common-Integer-Polymatroid-Bases-with-Binary-Capacities-October-5-2026/build/sections/introduction.tex), blob `c74bce3869be3469749091b6f3ab60dbf61a81fa`: precise imported theorem. This is the central dependency. The manuscript assumes exact oracles, equal total rank, binary capacities, worst-case polynomial oracle/bit complexity, and exact-zero output. Selected supplementary sections were inspected for the oracle tools and counting framework, not fully verified.
- [Family 114 Lean scope](https://github.com/openai/math/blob/main/lean/docs/114.md): the listed formalization covers common matroid bases, not the general binary-capacity statement. Do not infer a formal check of the latter.
- [AxiomMath/erh-totally-real README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md), blob `45d32957cf2ea12564176713cbfa745dd514d4a5`: source survey only.
- [ProveIt/docs/incoming](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming): directory listing inspected; binary archives were not comprehensively opened. The absence of a title match is not proof of novelty.

## Classical inputs
- Edmonds' greedy and polymatroid intersection theorems.
- Exact submodular minimization: Iwata, Fleischer, Fujishige (2001), https://arxiv.org/abs/math/0004089.
- Rational LP via strong separation: Grötschel–Lovász–Schrijver (1988).
- Crossing-submodular full truncation: Frank and Király (2013), https://doi.org/10.1016/j.orl.2013.03.009. The source discussion and Theorem 1.1 state the fully submodular representation and integral truncation via tree compositions; the paper derives a polynomial-bit oracle from anchored SFM and exact LP.
- Integral max flow; NP-completeness of perfect 3D matching (Karp, 1972).

## New deductions proved in the manuscript
1. Two ports per arc, a count-preserving affine bijection to two common polymatroid bases.
2. Exact convex-cost dual certificate, exposed faces and box restriction give a count-preserving reduction of the whole optimal set.
3. Binary bisection with explicit error bounds and deterministic feasibility checks gives almost-uniform sampling.
4. Coverage-rank projection counts distinct imbalance vectors without route multiplicity, including simultaneous routability in two networks.
5. Parsimonious 3D matching reduction gives the two-independent-constraint hardness boundary, even with individual feasibility.

## Novelty check and limitations
Targeted literature searches for approximate counting of submodular flows and optimal submodular-flow sampling surfaced classical submodular-flow optimization results, the source polymatroid-counting manuscript, and related base-polyhedron transformations. No directly matching statement was found in the inspected materials. This search was not systematic or exhaustive; novelty, precedence, and the correctness of the new proof require independent mathematical review. No Lean proof or production FPRAS implementation is supplied. No changes were made to the repositories.

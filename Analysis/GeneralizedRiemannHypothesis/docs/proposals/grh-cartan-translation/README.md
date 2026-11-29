# A cyclic translation proof of Cartan descent

Read **report.pdf** for the seven-page proposal and **report.tex** for its editable source. Sections 1–4 locate the original ingredient in the Dirichlet GRH proof and give its replacement. Section 3 gives a short proof by a homogeneous triangular basis and a second proof by a marked translation. Section 4 removes the subgroup induction by an identity of finite group sets. Section 5 exhibits an exact order-two obstruction. Sections 6–8 give the affected source regions, comparison with the proposal collection, integration steps and verification evidence.

## What the certificates establish

* **Marked translation.** `MarkedTranslation.marked_translation` proves the identity for the marked operator's p-th power. `BlockFiber.concrete_fiber_exact` combines it with projection to the required grade and proves both adjacent-fiber kernel–image equalities, including for infinite coefficient modules. `CarryExact.explicit_lift` separately proves the abstract lifting argument for every intermediate power.
* **Equivariance and the complementary case.** `CyclicPower.raise_equivariant` proves equivariance for simultaneous coordinate permutations and linear coefficient endomorphisms. `FiberComplex.bijective_forward` proves the forward map is bijective in the coprime case. `FiberComplex.exact_at_both_terms` independently proves exactness for finite coefficients by a commutator calculation.
* **Descent.** `PointedTuples.pointedTupleEquiv_natural` and `LinearFrames.frameEquiv_natural` establish the two natural decompositions. `PointedTuples.descend_tuple_values` and `FrameDescent.frame_annihilator` prove the corresponding scalar and additive deductions.
* **Paper arguments.** The triangular-basis proof, the prime-to-p stabiliser cutoff, the exact order-two example and the application to the project category appear in the report. The replay transcript records the declarations checked in Lean.

The remaining integration work is to identify grade-supported functions with the project's diagonal permutation modules, package the maps and their images in the existing DiscreteModule and short-exact-sequence APIs, and apply the multiplicative invariant to disjoint unions and reindexings. The paper checks admissibility under z, the coefficient ring R, and the nonnegative rational target. An integrated rebuild through the public statements and a net Lean line count remain open.

## Reproduce the checks

The studied revision is `666230aaf3f280e9ad5ecb6e81fb88de834e47b3` of VladimirReshetnikov/ProveIt. A comparison at `f44e30bb3f62ad9472834c8fc0af22373d3e25e4` found identical Cartan and cocycle-count files and identical guide and proposal trees. The toolchain is Lean v4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

In a prepared checkout, run the following from its Analysis/GeneralizedRiemannHypothesis/Lean/grh directory, substituting the actual archive path. The script compiles the 15 modules in dependency order into a fresh temporary directory.

    lake env bash /absolute/path/to/archive/checks/replay_lean.sh

Run the following from the unpacked archive. All four Python programs use only the standard library. Use a checkout at the studied revision to reproduce the source line numbers.

    python3 checks/check_cartan.py
    python3 checks/marked_wrap.py
    python3 checks/triangular_basis.py
    python3 checks/source_audit.py /absolute/path/to/ProveIt

The evidence directory holds the arithmetic outputs, Lean replay log, source audit and revision comparison. The source audit traces 21 explicit call sites lexically and inventories the proposal texts. For the paper, run `latexmk -pdf report.tex` with a standard TeX Live installation. Source links in the PDF are pinned to the studied revision.

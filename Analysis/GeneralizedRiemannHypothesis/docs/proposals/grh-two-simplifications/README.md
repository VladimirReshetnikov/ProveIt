# Two simplifications in the theta-lift proof of Dirichlet GRH

Open **report.pdf** for the two proofs and the proposed changes to the Lean project. The editable master is **report.tex**. Keep **genus.tex** beside it.

| Section | Result |
|---|---|
| 2–3 | The additive Fourier transform of a conjugacy-averaged Bessel character is the normalized count of vectors with an independent Krylov list. The proof calculates the multiplicity of each compatible basis. |
| 4–5 | The actual paired-place phase has the required hook shape. Additive Plancherel replaces the compact-integral argument in the finite residue-group bound, and gives a stronger trace estimate. A shorter implementation can use the upper fibre bound and existing general linear group order formulas directly. |
| 6 | Inverse-frame residues distinguish definite unitary double cosets at fixed Hermitian Gram matrix. This removes a bounded adelic approximation and improves the class-number bound. |
| 7 | Exact computations, formal verification and comparison with prior proposals. |

## Scope

The reference is VladimirReshetnikov/ProveIt at `9728890ff07679e97537b5c8ff90a9c948f867b7`. The tree for the readable Lean project is `e9789acd882afd42f0c0004094049143e66ebc7b`. The two source modules directly affected are `src/New/Spanning/Unfolding/Moments.lean` and `src/New/UpperBound/Size/ClassCount.lean`. The later check at `14a6a5c3bfcba64efa6957ab9b6b3abe73ecfc64` covers the additional proposal and verifies the targeted source identities.

The full arguments are mathematical proposals. The supplied Lean files check individual components. Porting the compatible-basis count, the paired-place character, and the arithmetic glue into the source project is still required to measure net line counts, imports in a compiling replacement, or proof-checking times. The source comparison of 232 lines is the span of the current finite-mass derivation. The genus import counts are a static comparison localized to ClassCount.

## Build the PDF

With a standard TeX Live installation, run this command in the extracted directory. It reads the two TeX files and resolves the cross-references.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex
```

Two passes of pdflatex also suffice. The document uses Latin Modern, AMS fonts, geometry, mathtools, amsthm, booktabs, microtype, fancyhdr, titlesec, xcolor and hyperref.

## Reproduce the mathematics checks

Python 3.10 or later is suitable. Only the first script requires NumPy. It was run with NumPy 2.3.5. The other scripts use the Python standard library.

```sh
python3 checks/check_krylov.py
python3 checks/check_paired_phase.py
python3 checks/check_rank_six_flags.py
python3 checks/check_genus.py
```

The Krylov script compares each Fourier frequency in three small matrix spaces and checks additional full flags and a degenerate middle pairing. The phase test evaluates the inverse adjoint for the non-diagonal middle Gram. The rank-six test enumerates all partial flags for each of ten matrices. The genus test compares exact Gaussian-integer residue codes. Outputs are in **audit/** and **checks/**.

## Replay the Lean components

Use a configured Lean 4.35.0 project with Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` and its compiled dependencies. A configured checkout of the referenced readable grh project is suitable. Put the matching lake on PATH, then run

```sh
bash lean/replay.sh /absolute/path/to/configured/project
```

The script builds all four modules into a temporary directory and runs leanchecker on each. **audit/lean-replay.txt** records the local replay and an additional axiom inspection. Definitions used for extension and counting are in **lean/KrylovMoments.lean**. The separate **lean/KrylovFibers.lean** checks the scalar fibre by rank–nullity. **lean/HookFourier.lean** contains the subgroup Fourier identities. **lean/GenusResidues.lean** contains the quotient-code injection and auxiliary arithmetic lemmas.

## Inspect the sources and prior proposals

**audit/proposal-review.md** compares the thirteen directories at the reference revision, including the closest historical proposals and a published antecedent of the Fourier argument. **audit/late-snapshot.md** adds a second comparison because the repository changed while this report was being prepared. **audit/source-map.tsv** lists anchors, Git blob IDs and permanent links. The exact Git graph comparison for the genus module can be repeated with **audit/audit_genus.py** as described in **audit/genus_reproduction.txt**.

The project's guide credits Levent Alpöge with Claude for the proof. The report cites Andrew Sutherland's independent verification of the separate upstream commit and Jay Taylor's account of Lusztig's Fourier argument. All material in this archive concerning the proposed replacements is supplied for inspection and reproduction.

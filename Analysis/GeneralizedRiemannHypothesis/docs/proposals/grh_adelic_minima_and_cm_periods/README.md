# Two local reductions in the Dirichlet GRH development

Start with report.pdf. The recommended simplification counts short adelic-lattice vectors by their residues and uses a round ball to obtain an improved successive-minima bound. The second simplification computes the CM period normalization by an elementary Mellin–Poisson expansion.

The three TeX sources are report.tex, mellin.tex and evidence.tex. Compile report.tex twice with pdfLaTeX from this directory. A standard TeX Live installation with Latin Modern, microtype, amsmath, enumitem and hyperref suffices.

## Reproducing the Lean checks

Use the repository checkout at c89d59303a5c3ea518ebc1c2c00c6f98f9186aea, Lean 4.35.0 and Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. From the checkout's Analysis/GeneralizedRiemannHypothesis/Lean/grh directory, run the following after setting NOTE to the absolute path of this extracted archive.

    for file in "$NOTE"/lean/*.lean; do lake env lean "$file" || break; done

The five modules are independent. ResidueRank bounds branching for an arbitrary additive subgroup and a finite-dimensional number-field subspace. FlagResidues proves injectivity in flag coordinates. DyadicCount provides the finite recurrence and scale selection. BallFactorial bounds the ball-volume constant. GaussianMajorant proves uniform bounds and discrete summability for the analytic proposal. The accompanying execution transcripts record the standard axiom dependencies. These are component proofs. Both complete project-level replacements still require integration.

## Reproducing the arithmetic and numeric checks

Run these from the extracted archive. The first two use the Python standard library. The third uses mpmath 1.3.0.

    python3 checks/check_dyadic.py
    python3 checks/check_ball.py
    python3 checks/check_mellin.py

The three results files contain the observed outputs. To repeat the dependency and proposal inventory, point the source audit at the pinned checkout.

    python3 checks/source_audit.py /path/to/Lean/grh/src /path/to/docs/proposals

The source audit gives exact blob hashes, import chains and relevant theorem names. The comparison table includes every proposal directory in the pinned collection and the extra directory at 82133e18e1418c9cab0bd785857bdbe0b4aa15ba. The report distinguishes existing lines addressed from net savings, which require a complete port and build.

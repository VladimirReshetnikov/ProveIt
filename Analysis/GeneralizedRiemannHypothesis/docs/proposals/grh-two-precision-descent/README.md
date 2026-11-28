# Two-precision Selmer descent and two companion simplifications

Start with **two-precision-descent.pdf**. It proves that the tied-prime descent for Dirichlet GRH needs a slope at at most two precisions. The sufficient residue-field bound becomes `q > 2r min(2,e) + 1`. The 161-line `lean/DirectDescent.lean` is the recommended starting point for integration. Its inputs are the local-prime estimates and embeddings of the inactive rows. It constructs the unit and proves the terminal size bound. The optional modules in `lean/refined-bound/` check the more precise integer rank used in the paper.

The two complementary notes each have an editable TeX source and a compiled PDF.

| File | Result | Verification |
|---|---|---|
| `two-precision-descent.pdf` | Top precision and the current exponent suffice. A fixed prime-to-ℓ root of unity supplies the residue-field bound. | Paper proof, checked Lean descent theorems, exact finite tests and pinned sources. Arithmetic instantiation and full GRH rebuild remain open. |
| `quotient-sampling.pdf` | One-sided Poisson sampling directly on the compact quotient of the product of completions. | Paper proof, source audit and exact finite-group tests. |
| `single-peak.pdf` | One peak and a single approximant suffice for theta-product separation. | Paper proof and source audit of the circle action, reference kernel and constants. |

## Reproduce

The source analysis uses [ProveIt at 6e1b236f34f7](https://github.com/VladimirReshetnikov/ProveIt/tree/6e1b236f34f7840c014fac93343746acfa69223b/Analysis/GeneralizedRiemannHypothesis). The Lean version is 4.35.0 and the mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. The 32 proposal directories were identical at the later comparison revision `ec5a7fcb13902e7deaba45b12b8b3622b38f85e8`. Its bounded-height frequency update changes the input to the sampling argument and fits the companion unchanged.

1. Open a shell in a Lake project with the pinned toolchain and compiled mathlib dependencies. Run the following with the absolute path to the unpacked archive. The script compiles both Lean versions into a temporary directory and prints the axioms of each main theorem.

   ```sh
   lake env sh /absolute/path/to/check_lean.sh
   ```

2. From the unpacked directory, run the exact Python checks. Source verification takes a git checkout containing the specified ProveIt commit, regardless of the currently checked-out branch.

   ```sh
   python3 check_descent.py
   python3 check_sampling.py
   python3 check_sources.py /path/to/ProveIt
   ```

3. Rebuild the PDFs under a standard TeX Live installation.

   ```sh
   latexmk -pdf two-precision-descent.tex
   latexmk -pdf quotient-sampling.tex
   latexmk -pdf single-peak.tex
   ```

`checks.txt` records the actual verification results. `source-anchors.tsv` lists 38 source fragments, Git blob identifiers and immutable line links for the principal theorem. `prior-proposals.tsv` identifies the 32 proposal trees and their relation to the three changes. Physical line counts in the companion papers measure existing source intervals. A net Lean line count and any change in build time would require an integrated build.

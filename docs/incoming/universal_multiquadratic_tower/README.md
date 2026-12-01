# Universal multiquadratic tower

This archive contains an original research note deduced from the claimed results in the user-supplied repositories, under the instruction to assume their correctness. The main theorem concerns one infinite multiquadratic extension of Q with eventual exact half-degree rank growth for every rational elliptic curve, local square-class saturation, Northcott property, and eventual BSD control. It does not claim full BSD for arbitrary high-rank base curves.

## Contents

- `universal_tower.tex`: complete LaTeX manuscript (including references and source theorem identifiers).
- `universal_tower.pdf`: compiled manuscript.
- `check_squareclasses.py`: standard-library Python finite verification of the CRT prescriptions, local projections, fresh-prime independence, sign pairing, character-table orthogonality, and rank identity with arbitrary finite exceptional core.
- `verification.txt`: actual output of running the checker.
- `source_manifest.md`: exact repository paths and dependencies.

Build with `pdflatex universal_tower.tex` (repeat until references settle). Run the finite checks with `python3 check_squareclasses.py`. The numerical witnesses are deliberately small; they do not meet the Northcott height bounds, and no elliptic-curve L-values are computed. The proof of existence is in the manuscript. No formal proof in Lean or independent verification of the upstream conjecture proofs is supplied. A limited novelty search was conducted; priority is not established.

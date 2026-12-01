# Arbitrary class-number contrasts in clusters of almost identical totally real cubic fields

Research manuscript, 1 December 2026.

## Contents

- `paper.tex`, `paper.pdf`: complete 11-page human-readable proof, including precise source dependencies, novelty assessment and further research questions.
- `verify.py`, `verification.json`: exact finite checks of discriminant identities, irreducibility modulo 3, root brackets, a specific pair of squarefree discriminants, resultants, and local splitting-type counts. These checks do not constitute a formal proof of the asymptotic results and do not compute class numbers.
- `sources.md`: provenance and scope of the repository review.
- `requirements.txt`, `build.sh`, `SHA256SUMS.txt`: reproduction and integrity information.

## Reproduction

With Python 3.8+ and SymPy installed, run `python verify.py`. With a standard TeX Live installation (including lmodern, amsmath, microtype, booktabs, fancyhdr, hyperref), run `bash build.sh` to recompile the manuscript and rerun checks. The supplied PDF was compiled twice with pdflatex, with no overfull boxes or undefined references in the final log. The pages were rendered and inspected as a montage.

## Status

The mathematical argument takes two announced results as accepted, as requested: the OpenAI family 020 squarefree quartic theorem and AxiomMath's totally real ERH, including its stated literature inputs. No independent Lean verification is claimed. The theorem is a research candidate with a proof relative to those inputs; worldwide priority and the designation of a major breakthrough have not been established. All shifts and the number of fields are fixed before taking the asymptotic limit. The density conclusion does not give an explicit effective parameter bound for prescribed class-number ratios.

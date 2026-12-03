# A polynomial separation between fixed and adaptive arithmetic Ramsey problems

Research note dated December 2, 2026.

## Contents

- `paper.tex`: self-contained LaTeX manuscript, including the proofs, precise imported assumptions and references.
- `paper.pdf`: compiled nine-page manuscript.
- `verify.py`: standard-library Python exact arithmetic checks for the adaptive construction.
- `verification.txt`: output of the finite checks, generated locally.
- `sources.md`: provenance, novelty and scope notes.
- `Makefile`: reproducible build and test commands.

## Principal results

For each fixed k >= 3, let R be a Bernoulli-p subset of [N]. There is a polynomial interval of densities p = N^(-theta), with

    2/(3k-4) < theta < 1/(k-1),

where the following statements hold simultaneously:

1. For each fixed K_s-free graph chosen before sampling (s >= 3), with high probability every positive-relative-density subset of R contains an independent k-term arithmetic progression. The failure bound is uniform over fixed graphs, not an event simultaneous over all graphs.
2. With high probability there exists a triangle-free graph chosen after observing R and a subset of R containing a 1-o(1) fraction of its vertices in which every k-AP contains an edge.

The qualitative fixed-positive-density separation is unconditional (using classical Szemeredi and hypergraph containers). Under the assumed quantitative estimate in the web catalog's OpenAI family 159, the note proves stretched-logarithmic vanishing-density thresholds, sparse supersaturation, and a weighted infinite recurrence separation. The adaptive obstruction is unconditional and the exponent 2/(3k-4) is not claimed to be the sharp adaptive transition.

## Reproduction

Use `make` with a standard TeX Live installation, or run:

```
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py > verification.txt
```

The finite verification enumerates all possible collision ratios in normalized coordinates for k=3,...,30 and checks all subsets of [11] for k=3,...,7 (10,240 subset/length pairs). It is a regression check, not a Lean proof or validation of the imported density theorem. Independent mathematical review and a broader priority search are still needed before representing this note as a published breakthrough.

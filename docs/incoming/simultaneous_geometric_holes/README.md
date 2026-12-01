# Simultaneous holes in geometric progressions

The manuscript proves simultaneous avoidance for finite sets of multipliers, an exact criterion for families of decreasing perturbation rates, and a complementary theorem about returns of natural density one.

## Reading and rebuilding

Open `simultaneous_holes.pdf` for the typeset paper. Its complete source, including the diagram and bibliography, is `simultaneous_holes.tex`. To rebuild with a standard TeX Live or MiKTeX installation, run the following commands from this folder.

```sh
pdflatex -interaction=nonstopmode -halt-on-error simultaneous_holes.tex
pdflatex -interaction=nonstopmode -halt-on-error simultaneous_holes.tex
```

## Finite certificate

```sh
python3 certificate/verify.py
```

The script checks every center in the 61-residue model and uses exact fractions to extend the check to continuous parameter intervals. The final section of the paper and `certificate/README.md` explain how the finite example works. The general theorems have mathematical proofs in the paper.

## Source of the construction

The finite routing argument is adapted from [OpenAI family 084 at the inspected revision](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-geometric-case-of-the-Erdos-similarity-conjecture-October-5-2026). The bibliography identifies the earlier all-ratio and modulus-controlled results.

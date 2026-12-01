# Three-layer optical sampling and simultaneous generators on the unit circle

This archive contains two independent research papers, each with its editable LaTeX source, compiled PDF, and reproducible calculations.

## The support of depth-three linear optics

Start with `three_layers/three_layers.pdf`. The signed matching reduction resolves the depth-three case of Brod's worst-case exact-sampling question for freely paired modes. Every gate in the discrete reduction is the same balanced real Hadamard. The designated collision-free probability is a known power of two times the square of the input permanent. The reduction implies completeness for exact-counting equality and a second-level polynomial-hierarchy collapse for efficient correct-support generators.

The algebraic results in Sections 5 and 6 apply to continuously tunable variants. They use the permanent bounds from Anthropic's VP versus VNP development and OpenAI's family 108. The discrete complexity result uses classical inputs and the new depth-three reduction. Bounds for total-variation approximation and for a fixed geometric routing architecture remain open here.

Run these commands in the `three_layers` directory with Python 3.10 or later and a TeX Live installation.

```sh
pdflatex -halt-on-error three_layers.tex
pdflatex -halt-on-error three_layers.tex
python3 check_three_layers.py
python3 check_dyadic.py
```

The main TeX file includes `complex_projection.tex`. The checker for signed matrices builds the three physical gate layers, propagates amplitudes in exact arithmetic, and recomputes the permanent of the resulting sparse graph. The normalization checker includes repeated output modes. The files `checks.txt` and `dyadic_checks.txt` record their output.

For a small signed square matrix given as a JSON array of arrays, run the following to verify it and export the ordered pairings of all three layers.

```sh
python3 check_three_layers.py --matrix input.json --emit network.json
```

The exporter also verifies the permanent directly, which limits this command to small examples. All mode indices in the output start at zero.

## Simultaneous generators on the rational unit circle

Start with `unit_circle/unit_circle.pdf`. The paper classifies finite lists of rational circle points that all generate the reduced circle group at a positive density of primes. It gives the density in every reduced arithmetic progression, with equal densities in opposite classes, and extends the symmetry to the entire joint distribution of the subgroup indices. Its analytic premise is AxiomMath's zero-free assertion for Dedekind zeta functions of totally real fields.

Run the following in the `unit_circle` directory.

```sh
pdflatex -halt-on-error unit_circle.tex
pdflatex -halt-on-error unit_circle.tex
python3 check_circle.py --bound 1000000 --product-cutoff 1000000
```

The file `checks.txt` records the calculation over all 78,498 primes through one million. Primitivity is tested by exact modular arithmetic. The partial Euler product is evaluated numerically; the paper gives a separate bound for the omitted tail.

Both papers identify the results taken from the repositories and cite the closest earlier work located. The archive provides mathematical proofs and finite computational checks. The new theorems have not undergone proof-assistant verification or independent peer review.

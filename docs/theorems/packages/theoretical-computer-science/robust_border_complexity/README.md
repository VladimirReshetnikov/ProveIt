# Finite-precision arithmetic hardness on small rational test sets

Research note, December 2, 2026.

## Contents

- `paper.tex`, `paper.pdf`: nine-page proof and discussion.
- `verify.py`: exact illustrative checks with SymPy; output in `verification.txt`.
- `sample_grid.py`: independent uniform sampling of rational test matrices, using only Python's standard library. It implements the grid construction, not an efficient recognition test for successful samples.
- `SOURCES.md`: repository provenance and novelty-search scope.
- `SHA256SUMS`: archive file checksums.

## Main results and scope

Assuming the Anthropic border-circuit theorem AF-V02 as catalogued in ProveIt, a permanent or Hamiltonian-cycle polynomial of order m is separated from every division-free arithmetic circuit of at most s counted gates, for s = floor(m^(a*(log2 m)^(1/3))) and 0<a<c, by at most s+1 rational positive matrices. With probability at least 3/4 the specified sampler gives a common set for all such circuits, even when circuits are selected after the sample. The absolute gap is explicitly positive: at least 2^(-B), B=2^O(s^3) for a fixed box. The proof permits arbitrary complex constants and high-degree approximants. The interpolation converse gives a matching Theta(s) order for the number of fixed probes when s is much larger than m^2.

The precision guarantee is extremely weak; it is not hardness of approximation at practical precision, a Boolean complexity separation, or a practical lower-bound certification algorithm. The assumed lower bound has an unspecified absolute constant and threshold. Neither its proof nor the new asymptotic argument has been machine verified. The exact checks cover small illustrative cases only. No claim of exhaustive novelty verification is made.

## Rebuild and run

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python -m pip install sympy
python verify.py
python sample_grid.py 2 2 --box-bits 3 --output example.json
sha256sum -c SHA256SUMS
```

The example invocation illustrates the sampler only: the AF-V02 asymptotic hypothesis is not established for its chosen small parameters. The sampler takes m and s directly; the bound is conditional on the chosen s being below the border complexity of the target. Use `--both` to double the grid-size safety factor and obtain the paper's 3/4 simultaneous guarantee for both polynomials. The random success probability is over the sample generation, not a probability about the truth of the accepted source premise.

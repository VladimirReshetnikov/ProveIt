# One bit of high-temperature inference is hard

Research derivation, December 3, 2026.

## Main results

Accepting the ProveIt web catalog's Anthropic AF-V02 Laurent-series permanent lower bound, the paper proves a superpolynomial real-arithmetic expected-time lower bound for deciding the strict sign of a single spin marginal minus 1/2, on explicit connected bipartite graphs of maximum degree three. Every vertex of the same graph family works. The lower bound applies to randomized algorithms with two-sided pointwise bounded error, even on arbitrarily small open boxes meeting the decision boundary. The interactions can converge to independence arbitrarily fast.

The proof also establishes an almost-everywhere runtime-tail law on the two sides of the threshold. An independent rational-input result shows #P-hardness under polynomial-time Turing reductions using tie-free exact threshold queries on connected subcubic bipartite graph instances. A deterministic marginal approximation scheme is included to distinguish exact from approximate complexity.

## Files

- `paper.tex`: complete LaTeX manuscript, including detailed proof, source citations and further questions.
- `paper.pdf`: compiled manuscript.
- `verify.py`: deterministic standard-library Python checks using exact rational arithmetic. It checks path identities, graph counts and connectivity, small permanent encodings, threshold signs, odds recovery and the marginal recursion.
- `verification.txt`: recorded output from `python3 verify.py`.
- `export_graph.py`: exports the explicit graph H_n and algebraic substitution recipe as JSON.
- `example_n2.json`: exported graph of 56 vertices for n=2.
- `SOURCES.md`: provenance and novelty/status audit.
- `Makefile`: rebuild and test commands.

## Reproduction

```sh
python3 verify.py
python3 export_graph.py 2 > example_n2.json
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The graph export uses zero-based vertex and matrix indices. Its negative fields describe algebraic specializations only; actual decision instances have strictly positive fields near one.

## Verification status

The derivation is written in ordinary mathematics, not Lean. It relies on the catalogued AF-V02 assertion (as requested) and classical factor complexity; the upstream Lean proof was not rebuilt. Finite tests passed, but they do not establish the asymptotic bound or historical novelty. The independent counting-hardness and approximation results do not use AF-V02. No files were changed in the GitHub repository.

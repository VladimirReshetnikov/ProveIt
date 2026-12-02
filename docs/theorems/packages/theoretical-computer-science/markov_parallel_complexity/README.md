# A sharp parallel-complexity barrier for rapidly mixing Markov chains

Research note, 2 December 2026.

## Results

Conditional on the short-tree formula/depth lower bound in OpenAI family 379.2, this note proves a sharp `N^{Theta(log t)}` formula size and `Theta(log N log t)` binary division-free arithmetic circuit depth for one exact return probability (and the average return) of an `N`-state symmetric positive-definite stochastic matrix, for `3 <= t <= floor((log_2 N)^{1/3}/2)`. The hard kernels may be arbitrarily close to uniform, with fixed diagonal and nontrivial eigenvalues in `[mu/2, 3mu/2]`, for `0 < mu <= 1/(8N)`. Polynomial-size ABPs and circuits suffice. A separate transfer applies to polynomial spectral filters and to two chains agreeing on every earlier return at every state. The optional parallel-work upper bound also assumes family 379.6.

The proof does not establish a lower bound for division gates, bit complexity or any explicit numerical precision. It is not a Lean formalization, and exhaustive global novelty has not been established. The user-requested source theorems are premises, not independently verified by this package.

## Files

- `markov_parallel_complexity.tex`: complete proof, assumptions, comparison with prior ProveIt work, references and further questions.
- `markov_parallel_complexity.pdf`: compiled seven-page research note.
- `verify.py`: standard-library Python checks, using exact integer and rational arithmetic; includes exhaustive Boolean triangle checks, larger signed instances, exact kernel and moment checks, and coefficient interpolation.
- `verification.txt`: observed output of `python3 verify.py`.
- `sources.json`: source paths, content SHAs where retrieved, and role in the argument.

## Reproduce

```sh
python3 verify.py
latexmk -pdf -interaction=nonstopmode -halt-on-error markov_parallel_complexity.tex
```

A conventional TeX Live installation with `amsmath`, `amsthm`, `mathtools`, `lmodern`, `microtype`, `geometry`, `booktabs`, `hyperref` and `fancyhdr` is sufficient. The finite checks do not establish the asymptotic theorems or reverify the upstream results.

# Near-exponential barriers to population recovery from polynomially many traces per individual

Research note, 2 December 2026. The paper is a conditional extension of two results catalogued in ProveIt. It is not a claim that the underlying 2026 proofs have been independently checked.

## Files

- `paper.tex`: complete LaTeX source, theorem statements, proofs, comparison with previous work, and open questions.
- `paper.pdf`: compiled, 10-page research note.
- `check.py`: Python 3 standard-library finite-instance verification; rational arithmetic for trace laws, parity identities and Fourier expectations; high-precision decimal arithmetic for Hellinger inequalities.
- `checks.txt`: recorded output of `python3 check.py`.
- `sources.md`: source inventory and dependency notes.

## Reproduce

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 check.py
```

No external Python packages are required. The tests do not certify the imported theorems, and no Lean formalization is supplied.

## Main findings

- Under the imported quantitative trace lower bound, two disjoint known uniform populations of binary words of length N require at least exp(N^(1-o(1))) independent latent individuals to distinguish, even with N^A independent traces per individual for any fixed A>0. Their size K is exponential in N^(1-o(1)); the bound is K^Omega(log N). This is not an output-size lower bound: the task is binary testing.
- For populations with K=Theta(N^a), the lower bound is exp(Omega((log N)^2 log log N)) even with polynomially many traces per individual.
- With seed block boundaries revealed, the parity testing law is Theta(J_b^(-k)), with J_b explicitly defined in the paper. For fixed seeds, the threshold in repeated views is at (log k)/Chernoff information. These product-channel theorems are unconditional.
- The imported uniform quasipolynomial trace decoder yields a one-individual quasipolynomial-budget ordinary-trace test of the very same population hypotheses. It also gives general K-sparse population recovery using nearly linearly many individuals if sufficiently many traces are available from each.

The lower bound is for ordinary deletion groups as well as the stronger segmented model; the sharp matching upper bound and exact Chernoff phase transition are only proved for segmented data. The hard growing seeds are existential, not efficiently generated. Literature priority is not certified.

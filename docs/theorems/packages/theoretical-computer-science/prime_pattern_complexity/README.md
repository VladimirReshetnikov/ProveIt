# Exact prime patterns and large-factor profiles in subpower time

Research note, 2 December 2026. The main new construction is a bounded-event binomial-moment compiler for correlated prime-factor constraints. The imported arithmetic and admissible-sum theorems of Jiayan Ni are assumed correct, as requested. The result is conditional on those inputs, and its literature-wide priority has not been established.

## Contents
- `paper.tex`, `paper.pdf`: complete mathematical statement, proofs, complexity accounting, source references, limitations and further research questions.
- `verify_small.py`: independent, exact finite checks of the reductions. It deliberately uses slow enumerations, not the imported fast counting machinery.
- `verification.txt`: captured successful verification output.
- `SOURCES.md`: source audit, dependencies and scope.
- `Makefile`: build and validation commands.
- `SHA256SUMS`: checksums of delivered files (excluding itself).

## Reproduce
With Python 3.9+ and a standard TeX Live distribution with AMS math, Latin Modern, microtype, hyperref and fancyhdr:

```
make
make check
sha256sum -c SHA256SUMS
```

Run the checksum check before rebuilding the PDF; the PDF may have build-dependent metadata. The finite checks do not independently certify the imported results, implement their fast algorithm, or establish asymptotic bounds by experiments. No repository modifications were made.

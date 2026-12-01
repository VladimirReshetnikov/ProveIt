# Rank-compressed signed tensor networks for exact degree-constrained forest counting

Research note, 2026-12-01.

## Contents

- `forest.tex`: self-contained LaTeX manuscript (proof of the transfer theorem, exact upstream hypothesis, complexity analysis, related work, further questions).
- `forest.pdf`: compiled manuscript.
- `verify.py`: standalone Python 3 reference checks (standard library only).
- `verification.txt`: output from executing the checks.
- `SHA256SUMS`: checksums for the four files above and this README.

## Reproduction

```
pdflatex -interaction=nonstopmode -halt-on-error forest.tex
pdflatex -interaction=nonstopmode -halt-on-error forest.tex
python3 verify.py
sha256sum -c SHA256SUMS   # check the original delivered files, before rebuilding
```

The claimed asymptotic algorithm uses the Boolean tensor contraction theorem in OpenAI's `The Exponential Time Hypothesis is False`, 2026-10-25, source `build/quantitative-reduction.tex`, blob SHA `80389ac39d987133b71b2ddc2593e6fcdd99871a`:

https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex

The source theorem is accepted as an assumption of the research task. The new reduction is proved in the manuscript; the upstream theorem is not independently audited or implemented in the Python code. The code uses finite, deliberately small examples, brute-force row support and realized-metadata enumeration. It checks the mathematical identities and does not exhibit the theorem's fast runtime. No new Lean/Rocq verification is claimed.

The primary candidate novelty is the arbitrary local degree-list, optional-root forest problem with unbounded selected indegrees and the full univariate local-statistic profile. The cited Tulsyan paper already reports exact Hamiltonian-cycle counting with a rank-encoded bound. No priority claim is made for that result or for signed network techniques generally. No comprehensive priority search was completed.

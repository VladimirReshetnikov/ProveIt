# Sharp Rank-Deficiency Laws Under Independent Random Observations

Research note, 3 December 2026.

## Contents

- `paper.tex`: self-contained LaTeX source with theorem statements, proofs, exact imported hypotheses, limitations, citations, and further research questions.
- `paper.pdf`: compiled 10-page paper.
- `verify.py`: dependency-free exact finite checks (Python 3).
- `verification.txt`: recorded output of a successful verification run.
- `SHA256SUMS`: integrity checks for the four files above plus this README.

## Reproduction

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
sha256sum -c SHA256SUMS
```

Verify checksums before rebuilding if you want byte-for-byte integrity; a newly generated PDF may have different metadata.

## Results

1. Sharp singularity probability for a symmetric random sign core plus arbitrarily many independent sign rows, including heterogeneous biases. The error scales with the effective observation mass (sum of negative log collision probabilities), not simply the number of rows.
2. Sharp corank-one and corank-two exponents for symmetric homogeneous bits of fixed bias below one half; uniform upper bounds for rank-two mean patterns and extension under additional random bit observations.
3. Strict exponential separation between single and multiple zero eigenvalues for biased signs, including heterogeneous observations and a Hamming-robustness corollary.
4. An explicit rational PSD update transferring every nullity threshold of a stacked rectangular integer matrix to a square symmetric matrix, with arbitrarily small perturbation norm.
5. A fixed-total-ones analogue for bit cores (diagonal entries included).

## Source and status

The non-elementary assumptions are the two sharp sign singularity results and the uniform biased-bit column estimate in OpenAI family 239. The source is pinned to `3344da59991ed94f9ba711217b29c1d760badfa6` in the paper. The ProveIt main-branch package index was inspected (README blob `e478efcf64dd03b7359a72da9cc19527b960e4cf`), including a targeted title search; the web catalog and family 239 statements were read, and the precise column estimate was confirmed from its original LaTeX source (blob `781025061b7f7d0212f1e2c1f39cae6188a31024`). A targeted public literature search found general exponential rank bounds but no identical theorem statement. This is not a comprehensive priority review.

The proofs are conditional on the upstream results, assumed correct as requested. The elementary deductions are given in full; they have not been independently refereed or Lean-formalized. The exact finite tests are regression checks of algebraic and finite probability steps, not proofs of the asymptotic inputs. The sharp second-nullity rate for fair bits and the exact second-nullity exponent for biased signs are not claimed. No repository changes were made.

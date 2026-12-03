# Hidden complexity and a sharp convolution transition

Prepared on 2 December 2026 from the ProveIt theorem collection.

## Read first

`report.pdf` is the complete paper. Its editable source is `report.tex` with
the files in `sections/`. The paper derives three results under the user's
instruction to accept the claimed ProveIt inputs:

1. **Succinct star-tensor conversion:** a canonical rate-one comparison
   problem is coNP-complete even though every proper grouping of the
   two tensors makes them linearly isomorphic. The reduction has a
   quantitative polynomial-bit rate gap.
2. **Hidden Markov returns:** all individual-state returns through a
   prescribed horizon can be fixed while the next averaged return has
   exact arithmetic exponent 9/8 in dense input size. Subpolynomially
   growing horizons are also covered.
3. **Twisted XOR convolution:** if N = 2^n and the binary commutation rank
   is 2r, the total-operation overhead is controlled sharply by
   max(sqrt(n), 2^(r/4)). The critical commutation rank is
   4 log2 log2 N. A single cubic scalar retains the same phase diagram.

The report gives full proofs, precise input models, explicit source
dependencies, and a comparison with the existing catalog. These are
derivations relative to the accepted premises, not an independent
verification of those premises or a proof-assistant formalization.

## Contents

- `report.pdf`, `report.tex`, `sections/`: complete paper and editable source.
- `code/verify_star_conversion.py`: exact checks of the tensor reduction.
- `code/verify_star_independent.py`: an independent exact checker of the
  construction and the paper's rational rate-gap certificates.
- `code/verify_hidden_returns.py`: exact rational Markov construction checks.
- `code/verify_twisted_xor.py`: exact finite-field algebra and transform checks.
- `code/make_figures.py`, `figures/`: reproducible theorem plots.
- `outputs/`: recorded outputs from the verification scripts.
- `outputs/star_example_program.json`: an explicit 65-node tensor-expression
  DAG for a satisfiable two-variable example.
- `source_manifest.json`: pinned source paths, URLs, and downloaded-text hashes.
- `PRIOR_ART_AND_SCOPE.md`: overlap analysis, targeted literature checks,
  and the boundaries of the novelty claim.
- `SHA256SUMS`: checksums for all other delivered files.
- `requirements.txt`, `Makefile`: reproduction instructions.

## Reproduce

Use Python 3.10 or later, SymPy, NumPy, Matplotlib, and a standard TeX Live
installation containing pdfLaTeX, Latin Modern, and the packages named in
`report.tex`.

```sh
python3 -m pip install -r requirements.txt
make verify
make paper
```

The three algebraic verifiers for the star tensors and twisted convolution
use standard-library exact arithmetic. The Markov verifier uses exact rational SymPy
matrices. A successful finite run checks the construction identities;
the asymptotic conclusions rely on the written proofs and their stated
inputs. The figure shows proved exponent formulas, not performance data.

## Snapshot and computational scope

Repository: `VladimirReshetnikov/ProveIt`.
Commit: `32c005025df9c00675e0ad566e1e9a67ec246f94`.

Tensor hardness is measured in the size of succinct direct-sum/product
expressions. The expanded dense tensors may be exponentially larger.
The Markov and convolution bounds count exact arithmetic operations;
they do not assert matching Turing bit-complexity or fixed-precision
approximation lower bounds. The main text explains these distinctions at
each theorem. No changes were made to the source repository.

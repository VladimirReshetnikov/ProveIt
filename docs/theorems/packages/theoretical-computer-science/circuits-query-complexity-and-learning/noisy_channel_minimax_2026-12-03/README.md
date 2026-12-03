# The sharp minimax law for finite noisy channels

Research packet — December 3, 2026.

## Main result

For any known identifiable finite stochastic channel near a positive reference population, the sample count for TV accuracy ε with probability at least 2/3 is Θ(A²/ε²), where A is the reference-weighted average of inverse-Fisher evaluation norms. The lower bound holds when ε ≤ A/(8000 L sqrt(log(4N))), with L their maximum and N the latent alphabet size. For a transitive channel it is global and A² equals the inverse spectral trace.

For heterogeneous independent binary seed channels this removes the previous factors k+1 and sqrt(k) in the lower bounds at high accuracy: the sharp scale is [∏(1+1/J_i)-1]/ε². For all additive cube noise it is the sum of inverse-squared nonconstant Walsh coefficients divided by ε². Hidden common noise with a fixed mean but different reliability laws yields exponentially different sample complexity even when the optimal balanced one-bit information profiles coincide (using the catalogued one-bit theorem).

## Contents

- `paper.tex`, `paper.pdf`: self-contained 11-page mathematical manuscript, including the proof, explicit constants, examples, asymptotics, grouped trace applications, and limitations.
- `verify.py`: deterministic verification of finite-channel algebra, exact examples, and numerical constant inequalities.
- `verification.json`: actual results of running the script.
- `same_mean_examples.csv`: exact inverse-trace values for 64 dimensions for three reliability laws of mean 1/2.
- `sources.md`: repository paths, blob IDs, source status, and targeted literature notes.
- `proof_audit.md`: checks of the delicate mathematical steps and limits of the result.

## Reproduce

From this folder, with TeX Live and latexmk:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

With Python 3.10+ and NumPy:

```sh
python verify.py
```

The script uses exact `fractions.Fraction` arithmetic for the three closed forms and endpoint illustrations, and floating-point linear algebra for finite channels. The tests are not a substitute for the analytic proof. The PDF was built and visually inspected in a rendered page montage; no LaTeX overfull or undefined-reference warnings were found.

## Status and scope

The main finite-channel and hidden-noise sample theorems are unconditional, with a paper-level proof. The comparison to one-bit information and the hard deletion seed existence are conditional on the exact cited catalog results, as requested. The result does not extend the high-accuracy lower bound to arbitrary fixed error, and its explicit accuracy constant is smaller than in the earlier spectral paper. No matching global result for arbitrary asymmetric channels or unsegmented deletion traces is claimed. No new Lean formalization, external peer review, or verified literature priority is claimed. No repository files were modified.

# Quintic Gibbs ensembles with prescribed computability

Research archive prepared for Vladimir Reshetnikov, 30 November 2026.

## Result and status

Assuming the single-fold Diophantine representation theorem in the pinned
OpenAI mathematics repository, the paper proves that one integer polynomial
template of total degree at most five, with a common finite number of bosonic
modes, realizes every computably enumerable Turing degree in its Gibbs trace.
For every member, the vacuum is the unique ground state, the gap is exactly
one, the distinct spectrum is precisely the nonnegative integers, the
resolvent is compact, and the partition function is finite at every positive
inverse temperature. One fixed member has halting-complete thermal
normalization and one-mode thermal probabilities at every positive computable
inverse temperature.

Adding a positive computable occupation penalty makes the Gibbs state
computable and changes the gap to exactly `1 + epsilon`. The zero-penalty
limit has no computable convergence modulus in the nonrecursive cases.
Every positive occupation moment then diverges, while all moments of the
Hamiltonian energy and the Gibbs entropy remain finite.

The proof is complete **relative to the imported arithmetic theorem**. Its
transitive Lean proof was not rebuilt here, and the new operator/computability
theorems are not supplied as a Lean formalization. The source does not give
numerical coefficients of the universal single-fold polynomial; the
universal Hamiltonian and mode count are therefore existential. This archive
includes an effective algebraic compiler once a source polynomial is supplied,
not a numerical universal polynomial.

The exact simultaneous realization was not located in the targeted
primary-source search. Novelty and priority remain unconfirmed. The paper
credits earlier Diophantine bosonic encodings, noncomputable algorithmic
partition functions, and computability-restoring penalties.

## Contents

| File or directory | Purpose |
| --- | --- |
| `polynomial_gibbs_trace.pdf` | Complete mathematical paper |
| `polynomial_gibbs_trace.tex` | Editable LaTeX source |
| `polynomial_gibbs_trace.bbl` | Generated bibliography for convenient rebuilding |
| `references.bib` | Primary-source bibliography |
| `source_manifest.json` | Pinned revisions, inspected source paths, and hashes |
| `novelty_audit.md` | Prior-work comparison and limits of the novelty search |
| `code/` | Compiler, decidable examples, exact checks, and recorded output |
| `verification_summary.json` | Mathematical-review and artifact-validation scope |
| `SHA256SUMS.txt` | File hashes, excluding this hash list itself |

## Rebuild the PDF

On a standard TeX Live or MiKTeX installation with `latexmk`:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error polynomial_gibbs_trace.tex
```

Or run the conventional sequence:

```sh
pdflatex -interaction=nonstopmode -halt-on-error polynomial_gibbs_trace.tex
bibtex polynomial_gibbs_trace
pdflatex -interaction=nonstopmode -halt-on-error polynomial_gibbs_trace.tex
pdflatex -interaction=nonstopmode -halt-on-error polynomial_gibbs_trace.tex
```

The packages are standard: `geometry`, AMS mathematics packages, `mathtools`,
`booktabs`, `enumitem`, `microtype`, `xcolor`, `fancyhdr`, and `hyperref`.

## Reproduce the algebraic checks

Use Python 3.10 or newer. The recorded run used Python 3.12.14 and SymPy 1.14.0.

```sh
cd code
python3 -m pip install -r requirements.txt
python3 compiler.py example_square.json --output-dir generated/square
python3 compiler.py example_parameterized.json --output-dir generated/parameterized
python3 verify.py
python3 positive_sum_decoder.py
```

The source examples are `P(e,x) = e - x^2` and
`P(a,e,x) = e - a - x^2`. Both represent **decidable** sets and compile to
five physical modes. They check the implementation, not the uncomputability
of the existential universal example. External parameters enter the gate
equations but are excluded from total occupation.

The recorded checks cover 2,925 independently varied occupation tuples,
3,528 canonical square-example assignments, 4,032 parameterized assignments,
6,188 exact partition-sum states, and 25 positive-sum decoding queries. A
degree-eight input also compiles to quartic residual sum and quintic energy.
The tests use exact integer, symbolic, and rational arithmetic. The finite
partition interval is deliberately modest; no high-precision calculation of
a noncomputable number is claimed.

See `code/README.md` for the JSON input format, exact tail bounds, and the
interpretation of the generated dyadic data.

## Repository dependency

The mathematical input is family 242, *Single-fold Diophantine representations*,
in `openai/math` at revision
`3344da59991ed94f9ba711217b29c1d760badfa6`.

The actual solution entry point is
`lean/OAI/NumberTheory/SingleFold/Main.lean`. The `sorry` in the separate
`ComparatorChallenges/SingleFold.lean` is the comparison statement placeholder,
not the submitted solution. This distinction is documented in the paper.

Both repositories in the request were inspected. The final proof does not
import a result from `anthropics/formal-math`; its pinned screening revision is
recorded in the manifest.

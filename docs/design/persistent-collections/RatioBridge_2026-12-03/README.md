# RatioBridge

**Exact comparison and maximal coupling of related persistent probability distributions.**

This research package contains the paper, exact-rational reference implementation,
complete proofs, independent audits, and reproducible verification/measurement scripts.

## Main result

Store nonnegative weights on a fixed ordered universe of `n` coordinates. Point
assignment and multiplication of every weight in a coordinate interval take
`O(log(n+1))` arithmetic operations and preserve all historical versions.

For versions reached through a combined `k` point/range edits from a common
ancestor, a new pair index can be prepared in

`O(1 + k log(1+n/k))`, with the expression defined as 1 for `k=0`.

The index retains at most `min(n, 2k+1)` proportional coordinate runs, using
`O(r)` additional space while keeping the two input roots alive. It supports:

- exact total variation, overlap, and triangular discrimination;
- maximal coupled samples and direct common/residual samples;
- optimal refresh of a certified old sample, with expected work
  `O(log(r+1) + TV(P,Q) log(n+1))`;
- an optional sorted likelihood spectrum, prepared in `O(r log(r+1))`, for
  all-prior Bayes risk and all-threshold hockey-stick divergence in `O(log(r+1))`;
- direct sampling from `(P-tQ)+` for a threshold supplied at query time;
- maximal coupling of any two mixtures `(1-s)P+sQ` and `(1-t)P+tQ` using the
  same original pair index.

The key improvement is **pair preparation and retained space for shared
versions**. A single interval multiplication can change every normalized
probability, yet require only logarithmic pair construction and three retained
runs. Generic maximal coupling already has constant *unconditional expected*
marginal-oracle cost; the paper explicitly compares with that algorithm.

## Read the paper

- `paper/ratio_bridge.pdf` — compiled manuscript.
- `paper/ratio_bridge.tex` — main LaTeX source.
- `paper/validation.tex` — generated validation and measurement section.
- `figures/` — standalone PDF and PNG figures.

## Run the code

Python 3.10 or later is required. The core and exact tests use only the standard
library. All numerical inputs must be integers or `fractions.Fraction`; floats
are deliberately rejected.

```python
import sys
sys.path.insert(0, "code")
from fractions import Fraction
from random import Random
from ratio_bridge import WeightTree, RatioBridge

p = WeightTree(range(1, 9)).initial
q = p.scale(2, 6, 2)          # coordinates 2,3,4,5; all intervals are half-open
bridge = RatioBridge(p, q)

assert bridge.tv == Fraction(1, 6)
assert bridge.overlap == Fraction(5, 6)
assert bridge.run_count == 3

rng = Random(7)
x, y = bridge.sample_pair(rng)
old_sample = p.sample(rng)
new_sample = bridge.recouple_certified(old_sample, rng)

spectrum = bridge.spectrum()
error_at_prior_one_third = spectrum.bayes_risk(Fraction(1, 3))
excess_at_threshold = spectrum.hockey_stick(Fraction(4, 3))
```

The original `p` remains unchanged. `recouple_certified` assumes its input has
law `P` conditional on the chosen fixed pair. Selecting the target after seeing
the sample can violate that assumption. The checked `recouple` method also
checks positive source support, at the cost of a logarithmic tree read.

```bash
python3 code/demo.py
python3 code/verify.py
python3 code/experiments.py
python3 code/make_figures.py
```

`make_figures.py` additionally requires Matplotlib. For complete reproduction,
including two LaTeX passes:

```bash
python3 reproduce.py
```

Use `--quick` for smaller experiments or `--skip-pdf` when LaTeX is unavailable.
Compiling requires `pdflatex` with common packages (`amsmath`, `amsthm`,
`lmodern`, `microtype`, `booktabs`, `hyperref`, `fancyhdr`, `listings`).

## Verification and evidence

`results/verification.json` records exact test counts and source hashes.
The suite checks branching persistence, run certificates, zero revival,
structural frontier bounds, and statistics against direct rational calculations.
Its sampling checks enumerate every positive-probability Bernoulli decision
path on small inputs and compare complete probability mass functions with
independent formulas. They do not use statistical significance tests.

`results/measurements.csv` and `results/experiments.json` contain operation
counts, machine metadata, and descriptive timings. The manuscript's comparisons
use structural counts, with equal-TV assertions against a dense exact baseline.

## Scope and prior work

The construction is unconditional and uses no recent matrix-multiplication
assumption. Its proposed contribution is the extraction of a small sufficient
pair quotient from persistent trees, together with a retained sampling lift.
Persistence, maximal coupling, likelihood-ratio statistics, and divergence
identities themselves are established ideas and are cited accordingly.

- `research/prior_art.md` — primary-source literature comparison and search scope.
- `research/theory_audit.md` — independent proof audit and adversarial cases.
- `research/repository_sources.json` — pinned repository/source ledger.
- `research/manuscript_review.md` — final mathematical review, if included.

The scope is fixed coordinates, nonnegative rational weights, point assignments,
and multiplicative interval updates. Insertion, deletion, range addition,
distributed common-randomness protocols, and nine-language integration are not
implemented. Pair extraction is sensitive to structural sharing; independent
equal vectors can still require a linear traversal. Arithmetic-operation bounds
exclude arbitrary-precision bit costs. Sampling has bounded tree work and no
coordinate-proposal rejection loop; generating exact random integers has its
own random-bit cost.

## Package layout

```text
paper/          LaTeX sources and compiled PDF
code/           Reference implementation, tests, demo, reproduction scripts
figures/        Exportable figures
results/        Exact verification receipts and measurement data
research/       Source ledger, literature review, independent mathematical audits
reproduce.py    Complete reproduction entry point
```

Research date: December 3, 2026. This is a standalone research deliverable;
the referenced GitHub repositories were read without modification.

# Rank-Transport Reservoirs

**Persistent Samples under Compressed Population Changes**  
Research package prepared for Vladimir Reshetnikov, December 3, 2026.

The paper proposes a persistent data structure for maintaining a uniform
sample of exactly `s` distinct records while its population changes in bulk.
The sample remains uniform without replacement, and the transition minimizes
the expected number of changed sample records. The representation can avoid
both a scan of the old sample and enumeration of all changed population records.

## Main result

Let `A` and `B` be populations in one fixed integer universe of size `U=2^H`.
Let `S` be a uniform `s`-subset of `A`, with `s <= min(|A|,|B|)`. Define:

- `F`: visited blocks in the canonical comparison of the two populations;
- `r`: maximal nonzero constant-sign runs of `1_B - 1_A` in identifier order;
- `K = |S \ T|`: sample records replaced by the returned sample `T`;
- `L = H+1`.

Population-pair preparation takes `O(F)` tree/dictionary operations, with
`F = O(1 + r log(1+U/r))` and constant cost at `r=0`. For equal-size populations
or shrinkage, refresh, exact change reporting, and preservation of the old
sample take `O(F + K L)` operations and new space. Equal-size refresh needs
**no fresh random draws**. Shrinkage uses at most `K` unbiased bounded-integer
draws. Dictionaries have expected-amortized lookup cost; equality is exact
because full node tuples, not fingerprints, determine canonical identity.

Writing `a=|A|`, `b=|B|`, and `c=|A intersect B|`, the coupling achieves:

```
E[K]       = s (1 - c / max(a,b))
P[S == T]  = choose(c,s) / choose(max(a,b),s)
```

Both optima are proved in the paper. For `s=0`, use zero replacements and
agreement probability one, including empty populations.

For growth, the same structural bound has an additional, explicitly charged
`T_HG` term for an exact hypergeometric draw. The supplied integer-CDF backend
is correct but can be costly. It is not charged constant time.

## A concrete asymptotic separation

For populations of size `Theta(U)`, a sample of size `Theta(sqrt(U))`, and
replacement of `Theta(sqrt(U))` records in a constant number of intervals,
only `Theta(1)` sample records change on average. The proposed operation costs
`O(log U)` in expectation. Literal sample-scan and individual-record update
interfaces read `Omega(sqrt(U))` records on this family.

This comparison is against those named interfaces. It is not a lower bound
against every indexed bulk sampler and is not a claim of measured CPU speedup.
An output that explicitly materializes the whole sample still costs `Omega(s)`.

## What is new and what is prior work

Optimal expected overlap of simple random samples is established survey
sample-coordination work, including Mach, Reiss, and Schiopu-Kratina (JASA 2006,
DOI `10.1198/016214506000000320`). Reservoir skipping and hash-consing are also
classical. The proposed contribution is the compact persistent bridge, its
realized-change complexity bound, and the integration into a bulk-update API.

The research reviewed Durable7 and the recent ProveIt design catalog. Their
sampling proposals include single-draw coupling and independent pools with
replacement; this package concerns a fixed-cardinality subset without
replacement. The paper and source notes explicitly distinguish these laws.
No imported unverified complexity theorem is used. An exhaustive literature
priority claim, production-ready nine-language port, and proof-assistant
formalization are not asserted.

## Files

| File or directory | Purpose |
|---|---|
| `paper/paper.pdf` | Complete paper, proofs, examples, comparisons, results, further questions |
| `paper/paper.tex` | Main LaTeX source, including bibliography |
| `paper/verification_results.tex` | Result section generated from raw evidence |
| `code/rank_transport.py` | Standard-library reference implementation |
| `code/test_rank_transport.py` | Exact transition enumeration and persistence checks |
| `code/experiments.py` | Seeded structural operation-count experiments |
| `code/make_figures.py` | Rebuild figures and the numerical paper section |
| `code/example.py` | Small executable example and a uniform-sample example |
| `results/` | JSON/CSV verification evidence, trial counts, seeds and growth-cost accounting |
| `figures/` | Publication figures as vector PDF and PNG |
| `notes/source_manifest.json` | Source URLs and observed repository identifiers |
| `notes/proof_review.md` | Separate automated reasoning review, with model qualifications |
| `build.sh` | Full reproduction and PDF build command |
| `SHA256SUMS` | Integrity hashes for the delivered package files |

## Run

The structure, example, tests, and experiments need Python 3.10+ with no
third-party dependencies:

```bash
python3 code/example.py
python3 code/test_rank_transport.py
python3 code/experiments.py
```

Only figure regeneration needs Matplotlib:

```bash
python3 -m pip install matplotlib
python3 code/make_figures.py
```

The PDF can be rebuilt from the included source and figures without rerunning
the experiments:

```bash
cd paper
tectonic paper.tex
```

Alternatively, use `latexmk -pdf paper.tex` with a complete TeX installation.
`bash build.sh` runs the complete chain. The delivered PDF was compiled with
Tectonic, and all 17 pages were rendered for visual inspection.

## API example

```python
from random import Random
from rank_transport import Arena, sample_uniform, refresh

arena = Arena(height=16)
A = arena.assign(arena.empty, 0, 32768)
B = arena.assign(A, 0, 259, False)
B = arena.assign(B, 32768, 33027, True)

S = sample_uniform(arena, A, 256, Random(12345))
bridge = arena.compile_difference(A, B)
result = refresh(arena, A, B, S, difference=bridge)

assert arena.count(result.root) == 256
print(result.removed, result.added)
# A, B, S and result.root all remain valid immutable roots.
```

Place `code/` on `PYTHONPATH` when importing from outside that directory.
Root handles are private to one arena. A compiled difference validates its
arena and source/target pair before reuse. A sample must be a subset of its
source population. `validate=True` checks that precondition by a separate
scan; its work is not part of the advertised core bound.

## Validation performed

The production transition code passed exact rational enumeration for all
population pairs on a four-key universe and every feasible sample size:

- 628 transition laws; 1,041 conditional kernels; 1,767 random execution leaves.
- 209 growth laws and 419 non-growing laws.
- 48 exact initialization laws and 321 equal-size transitions with a forbidden RNG.
- 700 branching interval edits with canonical reconstructions, 500 branching
  sample refreshes, 108 complement selections, and exact change-list checks.
- A deterministic compressed sample with `2^38` members in a `2^40` universe
  was left unchanged using 159 bridge visits and 77 refresh visits, with no
  sample enumeration. This is a structural witness, not a uniformly generated
  sample or a distributional experiment.

The scaling experiment uses 40 independent initial samples at each of seven
universe sizes from `2^8` through `2^20`. It reports initialization, bridge,
refresh, dictionary and random-draw counters separately. Growth experiments
also expose binomial calls, CDF terms, and integer widths. Tree visits and
baseline record counts are different units, so no wall-clock speed factor
is inferred from them.

## Probability and space contracts

The probability law requires the old sample to be uniform conditional on the
population pair and the new draws to have their specified conditional laws.
A support/version schedule fixed independently of the samples suffices.
Selecting a parent or edit after inspecting sample contents may bias that law.
The deterministic realized-work bound still applies to every valid input set.

Uniform marginal samples at different versions need not be independent.
Samples are history-dependent: the paper proves that no single global sampler
can attain pairwise maximum agreement for every support pair simultaneously.
The arena retains all interned nodes, including intermediate update nodes;
the space bound counts allocation history. Garbage collection, cross-arena
imports, weighted fixed-size designs, and an arbitrary-order key universe
need additional engineering or analysis.

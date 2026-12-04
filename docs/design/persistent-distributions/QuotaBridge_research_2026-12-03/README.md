# QuotaBridge

## Persistent exact weighted samples with local resizing and optimal cohort repair

Research package prepared for Vladimir Reshetnikov, December 3, 2026.

The main paper is `paper/quota_bridge.pdf`; its complete LaTeX sources and
figures are included. The proposal is unconditional: it does not assume any
recent unverified mathematical or complexity result.

## Main result

For positive rational weights `w[i]`, a quota-`k` subset `S` has probability
proportional to the product of its selected weights. This is the
conditional-Poisson / conditional-Bernoulli distribution, not the successive
probability-proportional-to-size distribution.

After **O(nR)** exact-arithmetic preprocessing and scalar storage, where `R`
is the maximum quota, a retained sample can be resized from `k` to `l` in

    O(1 + d log(1+n/d)),  d = abs(l-k) > 0,

with O(1) work for d=0. Exactly d memberships change. An increase retains
every previously selected record; a decrease adds none. Historical sample
versions remain valid, and unchanged subtrees are shared. Adding or removing
one selected record costs O(log n), independently of the current quota.

A fixed-cohort bridge repairs quota-k samples after uniformly rescaling one
side of an explicit bipartition. Compilation costs O(k+1). Each subsequent
repair costs O(1+D log(1+n/D)) for D actual replacements, with O(1) accepted
repairs. It simultaneously minimizes expected replacements and maximizes
the probability that the entire sample remains unchanged.

The paper also proves the same resize bound for positive log-concave
hierarchical count potentials. That extension has an independent exact
verifier; the efficient public implementation implements the ordinary
product-weight law and the fixed-cohort bridge.

## Contents

| File or directory | Purpose |
| --- | --- |
| `paper/quota_bridge.pdf` | Complete research paper |
| `paper/quota_bridge.tex` | Main LaTeX source |
| `paper/hierarchical_extension.tex` | Hierarchical soft-balance theorem and proof |
| `paper/experiment_summary.tex` | Generated experiment table and commentary |
| `code/quota_bridge.py` | Persistent exact index, sampling, resize, rank/select, metadata reweighting |
| `code/partition_bridge.py` | Exact fixed-quota cohort rescaling bridge |
| `code/test_quota_bridge.py` | Production-code probability boundaries, structure, and persistence tests |
| `code/verify_exact.py` | Independent exhaustive rational-probability verifier |
| `code/verify_hierarchical.py` | Independent hierarchical-model verifier |
| `code/operation_counts.py` | Reproducible structural work experiment |
| `code/make_figures.py` | Vector figures and generated LaTeX table |
| `code/README.md` | Detailed API examples and conventions |
| `results/` | Exact verifier logs, production test log, raw CSV, validation metadata |
| `figures/` | Vector PDF figures and PNG previews |
| `notes/sources_and_novelty.md` | Source audit and originality boundary |
| `SHA256SUMS` | Checksums of the included deliverables |

## Reproduce the checks

Python 3.10 or later is sufficient for the mathematical code and tests.
They use only the standard library.

```bash
python3 -m unittest discover -s code -p test_quota_bridge.py -v
python3 code/verify_exact.py
python3 code/verify_hierarchical.py
```

The included checks report:

- 203 exhaustive ordinary quota-transition cases and 296 ordinary cohort-tilt cases.
- 139 exhaustive hierarchical quota-transition cases and 100 hierarchical top-cohort tilts.
- 45,524 exact integer CDF draws across 104 conditional atoms in the production code.
- 1,200 branching quota resizes and 1,890 cohort repairs in structural tests.
- Eight passing production tests, including source-index binding, old-version
  preservation, rational arithmetic, and membership/rank/select boundaries.

The distribution checks compare exact rational probabilities of every subset
in the tested finite cases. They are not Monte Carlo goodness-of-fit tests.
The mathematical proofs establish the general results.

## Reproduce operation counts and figures

```bash
python3 code/operation_counts.py --output results/operation_counts.csv
python3 code/make_figures.py
```

The experiment has 56 rows: eight population sizes from 64 through 8192,
quota cap 32, seven transitions, and 40 trials per row. Weights are
`1 + (37*i) % 17`, and the seed is fixed in the script.

At n=8192, a local 15-to-16 resize visits 14 sample nodes and uses 13 CDF
comparisons. Fresh quota-16 generation under the same compiled index averages
160.825 visits and 170.825 comparisons. The combined work proxy is therefore
27 versus 331.65 (12.28 times). This is a structural-operation comparison, not
a measured wall-clock speedup or a bit-complexity claim.

Plot generation requires Matplotlib; the supplied figures were generated
with Matplotlib 3.10.8. The PDF can be rebuilt from the included figures
without installing plotting dependencies.

## Rebuild the paper

```bash
cd paper
tectonic -X compile quota_bridge.tex
```

The delivered PDF was compiled with Tectonic 0.17.0. A complete pdfLaTeX
installation can also compile the source; run pdfLaTeX enough times to
resolve its references. `make paper` uses Tectonic, and `make test` runs the
three check commands.

## Important operation contracts

1. Complexity bounds count exact scalar arithmetic, comparisons, pointer work,
   and exact bounded-integer draws. Rational bit lengths and random-bit costs
   are additional; the paper gives an explicit integer-input analysis.
2. Samples are bound to their source weight index. A point reweight creates
   metadata for a different law and does not silently repair old samples.
3. Point-reweight metadata costs O(R^2 log(1+n/R)); the low update bound is
   for sample resizing, not arbitrary weight changes.
4. Cohort repair assumes the fixed partition is already at the sample root.
   Arbitrary newly specified subsets or intervals are outside this interface.
5. Statistical guarantees assume valid incoming sample laws and requests
   independent of revealed sampled identities, unless separately justified.
6. Sibling versions can be correlated. Nesting holds per operation; a resize
   round trip need not return the original realization.
7. Returning a handle and changed IDs avoids full sample enumeration.
   Enumerating k IDs is a separate output operation.

## Originality and comparison

Nested conditional-Poisson sampling, covering couplings, product trees, and
sample coordination are prior art and are credited in the paper. The proposed
contribution is the compiled persistent local coupling, the sharp dependence
on changed records, and the exact fixed-cohort repair guarantee. The source
review found no equivalent logarithmic persistent resize bound, but this is
a research proposal rather than a claim of certified worldwide priority.
The paper compares named approaches with their preparation and output costs
and includes further research questions.

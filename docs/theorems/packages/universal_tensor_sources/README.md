# Universal under Every Coarse View

Research archive prepared for Vladimir Reshetnikov, December 1, 2026.

The complete manuscript is `paper.pdf`; its editable LaTeX source is `paper.tex`.

## Main result

One explicit source tensor can produce **every perfect-matching tensor after every grouping into at most r parties**. A specified reflection target nevertheless has global conversion cost of order `sqrt(d / log r)` on the constructed grids.

More precisely, put

```text
t = ceil(log2 r),  d >= 4t,
k = 2 ceil(sqrt(d/t)/2),  N = k^d,  q = (2r)^(4d).
```

The source is a direct sum of at most `r^(2N) + 2` matching tensors, each using q-valued wires. It is fixed before the grouping or matching target is chosen. For the reflection target T,

```text
(1/8) sqrt(d/t) <= assisted border cost(S,T)
                  <= exact cost(S,T) <= 2k <= 4 sqrt(d/t).
```

The strongest lower-bound model permits algebraic border restrictions over the algebraic closure, catalysts of unrestricted dimension returned exactly, and a common-diagonal resource of dimension `R_n` with `log R_n = o(n)`.

For a fixed even k, choose `d = u k^2` and `r = 2^u`. Then `r = N^delta` with `delta = 1/(k^2 log2 k)`, and the cost lies between `k/8` and `2k`. Thus, for any prescribed factor A, taking k > 8A gives an infinite family where even a fixed positive power of N merged groups cannot detect that factor-A obstruction.

## Additional theorems

1. **Exact Euclidean price optimum.** On grouping by the first s coordinate halves, and when the fine grid's normalized width W satisfies W >= 2s, the smallest fine-grid price of any direct sum of matching tensors able to produce the grouped reflection target is exactly `(N/2) sqrt(s)/2 * log2(q)`. A single half-grid-shift matching attains the minimum. The lower bound allows cooperation among arbitrarily many direct-sum components, at every finite q.
2. **Optimal order for this geometric certificate.** A matching source passing all groupings into at most r parties cannot receive an original-grid Euclidean conversion certificate larger than `2 sqrt(d/floor(log2 r))`, in the stated dimension range. This concerns that particular certificate, not a universal upper bound on actual conversion costs.
3. **Universal-library size.** For even r dividing N, a library where every balanced grouped matching target can be obtained from one selected component must contain at least `ceil((N-1)!! / ((N/r)!)^(r/2))` matchings. Its logarithmic size is of order `N log r` in the relevant regime, matching the construction's order.
4. **Finite assistance tradeoff.** The manuscript gives an explicit inequality for every finite conversion, and an exponential lower bound on diagonal assistance when the source-copy rate is too small.

## Relationship to the supplied collection

The prior `tensor_spectrum_conversion_gap` package establishes the at-most-three-group case and explicitly asks about fixed r > 3 and quantitative border variants. This archive answers those two questions within that framework and gives growing-r and universal-target extensions.

The only substantial external mathematical input is the finite-dimensional Euclidean-price theorem from the user-selected OpenAI paper, accepted as requested. The elementary transport and routing ideas are adapted from the earlier ProveIt packet and are fully reproved. Source snapshots, dependencies, and novelty boundaries are documented under `provenance/`.

These are proved extensions relative to that accepted input. The literature check is limited; worldwide priority is not certified. This archive contains no Lean formalization and makes no claim of deterministic LOCC conversion or approximately returned catalysts. The source is finite and explicit, but its list and local dimensions can be very large.

## Reproduce the checks

From this directory:

```sh
python3 code/verify.py
```

Only Python's standard library is needed. The recorded run passed:

- 594 matching cases, including 294 exhaustive four-vertex cases;
- 2,461 exact integer assignment primal-dual certificates;
- 594 exact group-preserving factor permutations and 4,704 binary tensor-entry comparisons;
- 9 exact routing instances and 77 parameter cases;
- 108 further random matchings for the displacement/sharpness estimates;
- 18 half-grid-shift equality constructions;
- all 3,360 balanced colorings in six small counting instances.

Square-root/logarithm comparisons are labeled numerical diagnostics. Feasibility, assignment certificates, factor permutations, routing, coordinate totals, and coloring counts use exact arithmetic. Finite tests support the implementation; they do not prove Euclidean prices or substitute for the manuscript's proofs.

The optional figure generator requires Matplotlib:

```sh
python3 code/make_figure.py
```

To rebuild the PDF using a normal TeX Live installation:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
```

The figure PDF is supplied, so rebuilding the manuscript does not require Matplotlib.

## Contents

| File or directory | Purpose |
| --- | --- |
| `paper.tex`, `paper.pdf` | Complete statements, proofs, scope, and references |
| `code/verify.py` | Standard-library finite verification with exact assignment certificates |
| `code/make_figure.py` | Reproducible matching illustration |
| `figures/` | Vector PDF, PNG, and exact example data |
| `verification/summary.json`, `verification/run.txt` | Recorded checks |
| `verification/proof_review.md` | Independent model review and corrections |
| `provenance/sources.json` | Pinned source URLs and source-file hashes |
| `provenance/dependencies_and_novelty.md` | Dependency ledger and comparison with prior results |
| `SHA256SUMS.txt` | Integrity hashes for packaged files except itself |

Check integrity before rebuilding or rerunning scripts, which may update outputs:

```sh
sha256sum -c SHA256SUMS.txt
```

# Rigidity and vanishing-gap hardness for asymptotic graph tensor rank

AI-assisted mathematical research note, 2026-12-03. Start with **paper.pdf**.

## Main results

1. A converse to the common-diameter odd-cycle packing upper bound: when every packed odd cycle has length strictly less than `2W/b-3`, saturation occurs exactly for proper three-class partitions with crossing weights `(W-2b,b,b)`. Every maximizing Ptolemy–Zhou table collapses to the same three-distance-class geometry, with the two short distances equal. The result also gives every first directional derivative of the exponent at saturation.
2. An exact closed-form exponent for padded odd subdivisions of any graph whose fractional odd-cycle packing equals its cut deficit. In particular this applies to every planar weighted graph. The binary-bond construction has polynomial size, can have unbounded treewidth and unbounded odd-cycle deletion distance, and its exact log asymptotic rank is polynomial-time computable. The original unsubdivided planar graph is not claimed to have this formula.
3. A quantitative gap for padded triangle expansions of arbitrary graphs. If the base graph has `m` edges, `C3=Max3Cut(base)`, and `P=m(u-1)` padding edges with `u>=100`, then `M=2m+P` is the known maximum cut and
   ```text
   (m-C3)/(10^6 u) <= M+m/(4u)-Gamma <= m/(4u).
   ```
   Hence precision-sensitive rank-exponent estimation is NP-hard even for planar graphs of degree at most eight and an excess above the known maximum cut that tends to zero. For general graphs the perfect-completeness 3-coloring gap gives hardness within a fixed fraction of this vanishing excess.

## Files

- `paper.tex`, `paper.pdf`: full mathematical statements, proof, provenance references and further questions.
- `verify.py`: dependency-free exact rational checks, deterministic random marginal data, exhaustive small-graph checks, and constructive subdivision examples.
- `verification.json`, `verification.txt`: actual execution result, 20,061 passing assertions. The JSON includes exact exponent certificates for seven base graph examples and two triangle expansion examples.
- `SOURCES.md`: precise inputs and targeted novelty comparison.
- `PROOF_AUDIT.md`: proof-critical obligations, verification scope, and limitations.
- `Makefile`, `SHA256SUMS`: rebuild and integrity check.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 verify.py > verification.txt
make pdf
```

Python 3.8+ (standard library only). A normal pdfLaTeX installation with AMS packages, Latin Modern, microtype, booktabs, fancyhdr, hyperref and geometry builds the paper. The PDF may differ in metadata if rebuilt.

## Status

The exact numerical claims are mathematical deductions **conditional on** the recent source theorems listed as I1–I4, accepted as requested. These include the all-field rectangular matrix multiplication formula, CAT(0) spectral geometry, the complete-graph upper bound (already a premise of a ProveIt package), and the additional external recent odd Ptolemy polygon inequality. The newly proved geometry and rounding conclusions are unconditional implications for tables satisfying the stated constraints. No new Lean formalization, independent certification of the recent inputs, exhaustive worldwide novelty search, or resolution of the full general three-block conjecture is claimed. No GitHub files were modified.

# Sources and scope

Retrieved December 1, 2026, through the GitHub connector unless otherwise indicated.

## Primary premise

Josh Alman and Virginia Vassilevska Williams, *Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*, arXiv:2610.06783v1, October 5, 2026. Corollary 26 (selected-entry data structure); Section 5.2 (comparison-count reductions).

- https://arxiv.org/abs/2610.06783
- https://github.com/anthropics/formal-math/tree/main/3sum-apsp
- https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/PaperStatements.lean
- Retrieved source blob SHA: `158248acf61ca4cef6341cf131028114b1a8ca3e`. Repository main commit metadata: `487d55985d80f85f6b749248c513ec43eae38336` (2026-11-30).
- `PaperStatements.lean`, `Items.Corollary_26`, near lines 3964–3973: deterministic preprocessing time and space O(N^2/D^0.063), query O(D^0.437), for D^18 <= N and polynomial-size integer inputs.
- `IsDataStructure`, lines 3510–3520: semantics for repeated queries.
- `Lemma_37`, near lines 3040–3065: bucket decomposition for comparison counts.

The theorem in this note is a conditional implication from the stated premise, as requested. No independent re-compilation of the upstream formalization was undertaken.

## Additional repositories inspected for possible ingredients

- https://github.com/anthropics/formal-math — root README, 3sum-apsp README and source, eth README.
- https://github.com/openai/math — README and CONTENTS.md; family 107 documentation (`lean/docs/107.md`), related complexity entries. Its matrix multiplication exponent is not required by this proof.
- https://github.com/AxiomMath/erh-totally-real — README (its ERH results are unrelated to the present theorem).
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming — directory listing of archive names. Binary archives were not unpacked. No claim is made that this candidate is absent from all of those archives.

## Related literature and novelty search

- Chan, Vassilevska Williams, Xu, *Hardness for Triangle Problems under Even More Believable Hypotheses: Reductions from Real APSP, Real 3SUM, and OV*, STOC 2022. https://par.nsf.gov/servlets/purl/10347531 (random interval search and comparison counts; antecedent of the local selection machinery).
- Chan, Itakura, Ma, Yu, *3SUM Made Simpler (Without Matrix Multiplication), k-SUM Hypothesis Refuted for Odd k, and Real 3SUM/APSP Derandomized*, arXiv:2610.42012. https://arxiv.org/abs/2610.42012.
- Yilin Liu, *Faster deterministic min-plus matrix multiplication*, November 30, 2026. https://hexagonmath.org/pdf/2611.01425v1 (abstract reports a specialized O(n^2.991627) min-plus bound).

Focused public searches for median-plus matrix product, all-pairs order-statistic and weighted quantile/range queries, and triangle counting did not identify the exact static adaptive weighted query theorem. This limited search is not an exhaustive literature review. Prior work already contains Fredman comparison counts, selected-entry algorithms, and randomized interval isolation; the contribution argued here is the static reusable weighted distribution index, a simultaneous balanced-isolation guarantee, the global weighted selection reduction, and the analyzed tradeoff.

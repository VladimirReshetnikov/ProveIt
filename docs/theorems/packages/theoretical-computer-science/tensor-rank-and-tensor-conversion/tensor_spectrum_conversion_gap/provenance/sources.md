# Source inspection and dependency notes

Consulted December 1, 2026, via GitHub connector and targeted public literature search.

## Principal imported input

- OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, November 24, 2026 edition, Theorem 1.1 (Euclidean prices).
  - https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026
  - https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex
  - GitHub directory listed README (blob be4db1541e858fefe0545a95d303a6dbf0e10ec0), PDF (blob 454c78cb02f90e80dd10cfa59c3e46ea16a5b818), and LaTeX build sources. The README and introduction source, including the full statement of Theorem 1.1, were read. The theorem is taken as correct per the user's premise. Only its finite-site spectral-point properties and prescribed wire values are used. The complete proof of the imported result was not independently checked.

## ProveIt inventory (including web)

- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems
  - Top-level README blob: 1b56cea5a1dc3c90508f8aa890bcc51d345ece88.
  - RESULTS.md blob: eee7a581f30ecf39418e3da67bc2f03f547b738a (initial lines inspected, not the complete 757 kB file).
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web
  - README blob: 985b403abcdc6749a166aefe6a974b19fb85d911. Describes its coverage and pinned OpenAI snapshot 3344da59991ed94f9ba711217b29c1d760badfa6.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its
  - Family index, Euclidean geometry statement excerpts and matrix multiplication statement excerpts inspected; Lean files listed. The family index locates the Euclidean geometry theorem and companion papers.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/simultaneous_crossing_law_2026-11-30
  - README and directory listing inspected. This concerns simultaneous crossing decompositions and weighted rank bounds in a four-index setting; it is a related result, not a premise of the new argument.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/asymptotic_sum_formula
  - README inspected. It concerns asymptotic rank of direct sums of matrix multiplication tensors rather than multipartite matching-tensor conversions.

The repository is large; this is a targeted inspection of relevant sources, not a full audit of all packages, all 730 web manuscripts, or all Lean code. No repository modifications were made.

## Additional public theorem

P. Vrana and J. Zuiddam, *The asymptotic spectrum of tensors is connected*, arXiv:2611.34664v1, submitted November 25, 2026.
- https://arxiv.org/html/2611.34664v1
- Theorem 6.8 identifies non-crossing upper quantum functionals as spectral points; Corollary 6.15 gives their value on graph tensors as the weighted product of cut crossing dimensions. Both are used only to identify a class of spectral tests covered by our general compatible-cut result. They are not needed for the geometric lower bound or exact upper bound.

## Novelty and verification boundary

The targeted searches covered multipartite graph tensor conversions, direct sums of matchings, flattening rank separations, compatible-cut and non-crossing quantum functionals, and Euclidean spectral prices. They did not certify a prior theorem with the combined simultaneous saturation, exact tripartite coarsening and unbounded two-sided amortized conversion cost. We cannot certify global novelty, peer acceptance, or a solution to a previously named open problem. The additional mathematics is proved in the manuscript under the stated premise; the combinatorial verification program provides finite supporting checks, not a substitute for proof.

# Source review and assumptions

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems (main branch, inspected December 2, 2026 through GitHub connector).

The main catalog README (blob 0ef41b14351c2ae0b3bdfb96d35c5c0043926dd2) advertised 229 packages and 1,689 results; its theoretical-computer-science section listed 91 packages. The web catalog README (blob 985b403abcdc6749a166aefe6a974b19fb85d911) catalogued Anthropic, OpenAI and AxiomMath. The package index and selected relevant source files were inspected, not every package proof.

## Imported inputs

1. OpenAI 379.3, theorem `thm:main`: for each characteristic, the permanent outside characteristic two has degree-component Zariski border size at least exp(c (log n)^2/(log log n)^2) for sufficiently large n, with variables and scalars free. We use characteristic zero only.
   - Catalog: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.3-circuit-lower-bounds-for-hamiltonian.md
   - Pinned upstream statement: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L22-L32
   - This is an assumed manuscript claim; no new Lean audit is asserted.
2. Anthropic AF-V01/AF-V02: permanent exact and Laurent-series approximation circuit size exceeds n^(c(log_2 n)^(1/3)) for sufficiently large n in characteristic zero. Counts inputs and binary arithmetic gates; coefficientwise Laurent approximation as defined in source.
   - Catalog: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md
   - Definitions: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/README.md
   - Pinned upstream: https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Statement.lean

The web theoretical computer science index, plus the README entries for OpenAI 103, 107, 109, 115, 120, 130, 133, 138, 379 and 380 and statements of 107.1, 133.3, 379.3–379.6, and Anthropic AF-E01/02 were screened while selecting the topic. No other imported theorem is necessary for the lower-bound transfer. The approximation algorithm is proved directly.

## Related ProveIt packages

- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/logarithmic_girth_hardcore_circuits — README describes arithmetic hardness and approximation on logarithmic-girth cubic bipartite graphs. This is the closest existing result. The present restriction of all variables to a common face, planarity, all other activities fixed to one, and polynomial girth is the focus of the extension. This comparison is to the inspected README and catalog descriptions, not a complete proof-level novelty audit.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/expander_cut_research — arithmetic hardness for rooted cut polynomials on expanders.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/planar_laplacian_complexity_2026-12-02 — a different polynomial and exact arithmetic exponent.

## External prior-work screen

A targeted search for VNP-completeness of planar independence polynomials and boundary-variable hard-core complexity found classical antecedents, notably:
- S. P. Vadhan, The complexity of counting in sparse, regular, and planar graphs, SIAM J. Comput. 31 (2001), 398–427, https://doi.org/10.1137/S0097539797321602. The classical result already handles planar bipartite bounded-degree #P-completeness with interpolation.
- A dichotomy theorem for polynomial evaluation, theorem 4 and the preceding independence polynomial construction: https://citeseerx.ist.psu.edu/document?doi=4cfd712b142269a9c0ddee7fd6a79f954a3f4428&repid=rep1&type=pdf. Classical algebraic completeness precedes this note.
- D. Weitz, Counting independent sets up to the tree threshold, STOC 2006, 140–149. Classical correlation decay provides broader approximation results; the paper includes its own elementary proof for the needed range.

Priority for the precise conjunction of restrictions and quantitative bound remains open. The note does not present these classical component techniques as novel individually. No code was copied from repository packages.

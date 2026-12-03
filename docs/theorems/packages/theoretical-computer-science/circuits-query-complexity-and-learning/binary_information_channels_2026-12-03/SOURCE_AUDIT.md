# Source audit and dependency boundary

## Repository inspection

Accessed on December 3, 2026 through the GitHub connector:

- [ProveIt main theorem directory](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems): directory listing, README category/package index.
- [ProveIt web directory](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web): directory listing, README, OpenAI category indexes (theoretical computer science, combinatorics, number theory), Anthropic overview and k-CNF/ETH statements, AxiomMath ERH statements. The source collection is very large; this was a targeted survey, not a line-by-line reading of every package.
- [Family 119.1 statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/119-the-courtade-kumar-and-hellinger/119.1-sharp-binary-information-contraction.md), fetched Git blob `72fd4239393c34a0dd7982e8aead517ce2a36c00`.
- [Family 119 Lean scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/119-the-courtade-kumar-and-hellinger/lean.md), fetched Git blob `f19e78f08eee04287a10dbdaa8d014fc25d1c855`.
- [Prior hidden common noise package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/probability-and-statistical-mechanics/hidden_common_noise_research): read its README and the opening of paper.tex, blob `004429e4c2c6e02db5972b15bb96ff8002d82bb0`. Related probability package READMEs (binary_convolution_research, crossfield_consequences_2026-12-01) were also read. The hidden common noise paper is distinguished in the manuscript: its state is hidden, shared, and the main sharp formula assumes balance. The new paper's observed state permits general channel outputs, heterogeneous and correlated reliabilities, and biased summaries.

## Imported premise (only nonstandard mathematical input)

OpenAI, *Sharp binary-information contraction on the discrete cube*, September 24, 2026. Pinned revision `3344da59991ed94f9ba711217b29c1d760badfa6`.

- [Source manuscript](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026)
- [Scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/119.md)
- [Proof wrapper, actually fetched and inspected](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/InformationTheory/SoftChannel/Main.lean)
- [Comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SoftChannel204.lean) (linked in the fetched scope page).

Exact imported interface in mathematical terms: for every finite n, every u:{-1,1}^n -> [-1,1], and 0<=r<=1, with uniform input and independent BSC(r) coordinates, I(T_r u) <= psi(r psi^{-1}(I(u))). Equality for u=a x_i. The wrapper defines `OAI.SoftChannel204.softContraction : SoftContraction` by applying `CourtadeKumar.all_soft_contraction`; it also supplies `softAttainment` and the aggregate `fullMain`. The dependency closure was not rebuilt. Other catalog theorems (Anthropic, AxiomMath, etc.) are not used in this proof.

The ordinary finite entropy chain rule, conditional independence, data processing, moment determinacy on a compact interval, and basic real analysis are standard mathematical background; the rearrangement, rigidity, sharp coefficient and inverse curve proofs are provided in the paper.

## Targeted literature check

Searches included the phrases `Courtade Kumar most informative Boolean function binary input output symmetric channel general BMS channel mixture binary symmetric channels conjecture`, `most informative Boolean function arbitrary binary input symmetric output channel Courtade Kumar extension Gaussian erasure mixture`, `supermodular order comonotone coupling mutual information independent observations channel mixture most informative Boolean function`, and quoted variants of `most informative Boolean` and `binary-input memoryless symmetric`.

Relevant retrieved sources:

- [Kumar and Courtade, 2013](https://people.eecs.berkeley.edu/~courtade/pdfs/KumarCourtade_ISIT2013.pdf): original BSC question; cited from search metadata, not analyzed as a PDF.
- [Chen et al., arXiv:2609.24931](https://arxiv.org/abs/2609.24931): concurrent BSC theorem.
- [Mahdavifar and Beirami, arXiv:2609.26444](https://arxiv.org/abs/2609.26444): BSC theorem and reported multibit counterexamples.
- [Kramer and Saglam, arXiv:2611.05430](https://arxiv.org/abs/2611.05430): another recent BSC proof, encountered in search results.
- [Ky, arXiv:2610.10618](https://arxiv.org/abs/2610.10618): Hellinger bounds for antipodal decisions with extensions to independent binary-input channels; abstract encountered through SciRate. Related but not the fixed-initial-information Shannon theorem of this manuscript.

The search did not establish an existing identical theorem, but abstracts and index results are not enough for a comprehensive priority review. The comonotone extremality of supermodular functions is classical; no claim of novelty is made for this abstract coupling principle. The proposed contribution is the particular information supermodularity identity, its combination with the imported sharp BSC law, and the equality, sharp quantitative and inverse statements. The manuscript does not claim to be the first proof of the BSC conjecture or to certify the resolution of a separate prominent open problem.

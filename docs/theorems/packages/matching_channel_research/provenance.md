# Source and dependency audit

## Repository inspection

Inspected the requested directory and its web subdirectory through GitHub, using branch `main`:

* [docs/theorems/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `1e41dba980958375b11f21e19f60a3b0956cae27`: inventory of 117 packages and 787 theorem/proposition/corollary environments; explicitly says the work is not yet reviewed.
* [docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `985b403abcdc6749a166aefe6a974b19fb85d911`: inventory of Anthropic, OpenAI, AxiomMath snapshots, including 375 OpenAI result families. The OpenAI README index was filtered for potential topics. Selected families 076, 092, 093, 094, 095, 126, 171, 172, and 329 and nearby local package READMEs/statements were examined at varying depths. The catalog was not exhaustively read, and no exhaustive global duplicate search was performed.

## Imported input A

[Catalog statement, 126.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/126-exponential-semidefinite-complexity/126.1-exponential-psd-rank-of-positively.md), blob `0f2f60a393dbde08a7f7ba16a881620f5c0c12da`.

[Upstream theorem source at pinned commit](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/build/source/sections/introduction.tex#L37-L44).

Paraphrase: there is an absolute c>0, such that for every fixed 0<rho<1 and all sufficiently large even n, the real PSD rank of the odd-cut-by-perfect-matching matrix of K_n with entries |M intersect delta(U)|-1+rho is at least 2^(cn). The sufficiently large threshold may depend on rho. No varying-shift theorem is assumed. The proof of the new lower bound uniformly below the noise threshold uses block-diagonal addition of a constant to compare to one fixed shift. The source is used at manuscript level.

## Imported input B

[Local cubic matching manuscript](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/cubic_matching_research/paper.tex#L35-L53), blob `0e61a6ed030ae932458310bcd4a77257292d2e64`.

Structural transfer theorem: for even n>=32 there is a deterministic polynomial-time construction of a connected, bridgeless, simple cubic graph on N=n(2n-3) vertices with girth at least floor(log2 n)-2. Its partition into n odd paths gives a lift of each matching of K_n and a lift of every odd cut by taking a union of paths. The crossing counts are identical. These properties yield the submatrix needed in the new channel construction. No stronger lower bound for arbitrary cubic graphs is assumed.

## Nearby local packages inspected for overlap

* [Geometric SDP lower bounds](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/geometric_sdp_lower_bounds): optimization lower bounds for geometric cost families, not the channel capacity law.
* [Cubic matching](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/cubic_matching_research): structural and SDP transfer, arithmetic hardness, approximate counting. The present work builds on that graph family but introduces a different operational question and calculates capacity.
* Other inspected candidates: binary convolution, sharp reverse entropy, smooth volume/Ising locality, and web statements on convex-body covering and log-Sobolev inequalities. These are not dependencies.

## Literature comparison

Related foundational approaches were located through targeted web searches for PSD rank, exact prepare-and-measure simulation, correlation complexity, and channel simulation:

* Fiorini et al., Linear vs. semidefinite extended formulations, STOC 2012, [manuscript](https://homepages.cwi.nl/~rdewolf/publ/qc/ext_form_qc_conf.pdf). Section 3 relates PSD factorizations to quantum communication in expectation.
* Jain et al., Efficient protocols for generating bipartite classical distributions and quantum states, IEEE TIT 2013, [manuscript](https://www.cse.cuhk.edu.hk/~syzhang/papers/QStateGen.pdf). PSD rank characterizes quantum correlation complexity. Our normalization proof is included directly.
* Channel Simulation: Finite Blocklengths and Broadcast Channels, IEEE TIT 2024, [DOI](https://doi.org/10.1109/TIT.2024.3445998). Related assisted simulation, where asymptotic approximate and exact one-shot costs differ.

These sources show that the generic PSD-rank/quantum correspondence and rejection-sampling principle are not new. The candidate contribution is their application to this unflagged matching-cut channel, the uniform fractional-matching capacity law with an O(N^-2) error, the sparse high-girth family, and the quantitative noise discontinuity. The search was targeted, not a comprehensive priority investigation. No firstness claim is made.

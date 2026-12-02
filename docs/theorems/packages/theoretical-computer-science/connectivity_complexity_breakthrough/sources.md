# Source provenance

The GitHub connector was used to inspect the theorem collection, including its root README and `web/` index and the relevant Anthropic/OpenAI theory sections. The selected source snapshot is ProveIt commit `ed8b97f3ff88035ab98adce4edabb26c57fe75cc`. The proof focuses on connectivity counting and the new bounded-width #SAT theorems rather than asserting an exhaustive review of every theorem package.

## ProveIt sources (pinned)

| Source | Blob SHA (GitHub) | Role |
|---|---|---|
| [web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/ed8b97f3ff88035ab98adce4edabb26c57fe75cc/docs/theorems/web/README.md) | `985b403abcdc6749a166aefe6a974b19fb85d911` | Web theorem collection index |
| [Connected counting research, paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/ed8b97f3ff88035ab98adce4edabb26c57fe75cc/docs/theorems/packages/theoretical-computer-science/connected_counting_research/paper.tex) | `09effd3abffc3dd7f85734a5e5b90e6a1bc3ea97` | Closest prior internal result; approximate counting exponent scale, sparse hashes, modular cancellation, directions for improvement |
| [Anthropic AF-E01 catalogued statements](https://github.com/VladimirReshetnikov/ProveIt/blob/ed8b97f3ff88035ab98adce4edabb26c57fe75cc/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md) | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` | Uniform dependence on clause width and variable count |
| [OpenAI #378.1 catalogued manuscript theorem](https://github.com/VladimirReshetnikov/ProveIt/blob/ed8b97f3ff88035ab98adce4edabb26c57fe75cc/docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/378.1-the-exponential-time-hypothesis-is-false.md) | `734300dc2f30bd148ece70919487e8c6d89cd921` | Fixed-width bit-time, sparse-density improvement and polynomial-space statement |

Upstream links:

- [Anthropic `eth/MainResults.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean).
- [OpenAI manuscript, The Exponential Time Hypothesis is False](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L73-L85). The fixed-width bound here uses the manuscript statement, not a claim that this paper's entire reduction or sharper bound is formally verified.

## External sources / priority boundaries

- [Ishai, Kushilevitz, Ostrovsky, Sahai, STOC 2008](https://doi.org/10.1145/1374376.1374438): known linear-size pairwise-independent hashing. [Author copy](https://web.cs.ucla.edu/~rafail/PUBLIC/91.pdf).
- [Brehm, Ishai and Resch, ITC 2026](https://doi.org/10.4230/LIPIcs.ITC.2026.8): stronger bounded-independence constructions; confirms the classical pairwise-independence precedent.
- [A subexponential algorithm for the erasure logical error rate of sparse stabilizer codes, November 2026](https://aixiv.science/abs/aixiv.261111.000006): particularly Lemma 21 of the [paper](https://aixiv.science/pdf/aixiv.261111.000006v1.0.pdf#page=31), giving the polynomial-uniform all-length circuit formulation used in our proof. Also related to subexponential projected counting and complementary layer normalization. We do not claim these ideas in isolation as novel.
- [Cygan et al., FOCS 2011](https://arxiv.org/abs/1103.0534): consistent cuts / Cut & Count, the underlying parity cancellation principle.
- [Tittmann, Averbouch, Makowsky, EJC 2011](https://doi.org/10.1016/j.ejc.2011.03.017): vertex-induced subgraph component polynomial. Our single-gate interpolation uses a rooted variant; the new claimed reduction is compositional and leverages the imported #SAT scale.

Focused comparison with earlier work does not certify global priority. The old exponent and new exponent are upper-bound scales, not matching lower bounds. Exact subexponential counting on unrestricted graphs, derandomization of the relative counter, and a fast implementation of the imported engines remain outside this result.

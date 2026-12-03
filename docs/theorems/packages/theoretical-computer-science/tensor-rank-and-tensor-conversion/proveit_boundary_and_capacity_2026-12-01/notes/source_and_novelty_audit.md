# Source and novelty audit

Research date: December 1, 2026, America/Los_Angeles.

The inspected ProveIt snapshot is
[`f97b6ebdf6dc82fee04aee619f87c4768b6f09e0`](https://github.com/VladimirReshetnikov/ProveIt/tree/f97b6ebdf6dc82fee04aee619f87c4768b6f09e0).
The index states that its 177 packages contain 1,310 theorem/proposition/
corollary statements. It explicitly distinguishes a proof's presence in a
package from review or formal verification. The `web` subdirectory was
included in the search and comparison. Its vendor indices pin OpenAI,
Anthropic, and AxiomMath sources separately.

## Closest supplied sources

| Source | Role | Increment in this archive |
| --- | --- | --- |
| `tree_tensor_activation` | Prior exact common-tree extraction, minimal edge-price simplex, and symmetric-tree strict catalytic endpoint | Arbitrary hypergraph networks, arbitrary fields, cut-dominant minimal prices, general competing-cut catalytic criterion, and complete uniform hypergraph formulas |
| `tensor_dimension_hierarchies` | Prior graph-mixture extraction with a designated terminal wire | The present target is an all-party diagonal, and its cut geometry is different |
| `proveit_research_2026-12-01/tensor/critical_faces.tex` | Prior terminal-wire critical faces and finite-copy prefactors | No claim here to discover those prefactors; our endpoint exclusion only needs a vanishing normalized upper bound |
| `web/openai/.../379-euclidean-tensor-geometry-and-its/379.1-...md` | Motivation for studying simultaneous prices of shares | No dependence on its global Euclidean construction or the family's matrix-multiplication claims |
| `Analysis/GeneralizedRiemannHypothesis/Article/sections/lih.tex` | Motivating late-quantile rate and explicit finite-scale question `ana:q:condlaw` | Exact tilted critical window, total-variation laws, prefactors, logarithmic second-center displacement, and grid/logarithmic comparison |
| `lih.tex`, `ana:thm:medianheight` | Prior recognition of the ordinary median's finite-center correction | This earlier first-center observation is credited; the new focus is the second transition and its conditional slack |

The relevant full source files, not only the index statements, were read.
The JSON provenance file records immutable URLs and SHA-256 values for the
specific local source texts used in the comparison. The archive does not
redistribute the full source repositories.

## Established inputs

The tensor proof uses Vrana--Christandl's integer orthogonal representation
from *Entanglement distillation from Greenberger--Horne--Zeilinger shares*
([arXiv:1603.03964](https://arxiv.org/abs/1603.03964)), Naslund's diagonal
partition-rank lemma ([arXiv:1701.04475](https://arxiv.org/abs/1701.04475)), and
Strassen subrank duality as reviewed by Christandl--Vrana--Zuiddam
([STOC 2018](https://doi.org/10.1145/3188745.3188766)). The catalyst
telescoping construction is classical; see Chen, Chitambar, Duan, Ji, and
Winter ([arXiv:1003.3059](https://arxiv.org/abs/1003.3059)). These are credited
inputs, not claimed new theorems.

The extension of the monomial degeneration to arbitrary fields is proved in
the tensor paper with formal coefficient maps. It does not interpolate at
field elements, pass to an algebraic closure without descent, or assume that
positive characteristic preserves real coefficients of a general
degeneration. The geometric construction has integer exponents and surviving
coefficients one, which is why it applies to this family.

The spectral proof uses classical exponential tilting, local limit estimates,
and Laplace integration. Related primary sources include weighted gamma
large deviations (Saulis, 2002), conditional principles for weighted measures
([Gozlan, 2005](https://doi.org/10.1051/ps:2005016)), conditional small Gaussian
ellipsoids (Mayer-Wolf and Zeitouni, 1993), and sharp geometric probability
asymptotics ([Kaufmann, 2021](https://doi.org/10.15559/21-VMSTA182)). Endpoint
and saddle coalescence with complementary-error-function approximants is
classical ([DLMF 2.4(vi)](https://dlmf.nist.gov/2.4.vi)). The explicit spectral
centering and its consequences, rather than those general methods, are the
proposed new contribution.

## Particularly close recent antecedent

Vrana and Zuiddam's *The asymptotic spectrum of tensors is connected*
([arXiv:2611.34664v1](https://arxiv.org/abs/2611.34664)) constructs global
complex spectral functionals for noncrossing cuts. Laminar uncrossing shows
that every minimal cut-dominant point has such a representation. Together,
these provide an alternative complex-field realization in the graph case.
The hypergraph case follows as well by checking their irreducibility
criterion for a GHZ share across a cut. This last extension is explicitly
identified as our inference from their criterion.

Consequently the present work does not claim first discovery of complex
minimal-price realization. The arbitrary-field argument, general source
formula with its certified optimization, and combined activation/catalytic
consequences are the more useful statements to assess for novelty.

## Search scope and limits

The search combined the supplied repository's full local text with targeted
public searches for hypergraph GHZ extraction, direct sums of network
tensors, asymptotic spectrum cut prices, entanglement catalysis, weighted
gamma conditioning, and endpoint/saddle crossover asymptotics. Primary
sources were consulted for the classical inputs and close overlaps.

No matching statement of the exact logarithmic displacement and the two
boundary limits was found in that search or in the inspected ProveIt
snapshot. The combined arbitrary-field tensor theorems were also not located
as stated. This is evidence from a bounded search, not a theorem about the
literature. The manuscripts are research drafts with complete arguments,
prepared with AI assistance. Their status is neither external peer review
nor proof-assistant certification.

## Independence from the strongest catalog claims

No conclusion in the two papers depends on the catalogued matrix
multiplication exponent, on a new proof of GRH, or on accepting the whole
catalog as correct. The gamma probability theorem assumes a deterministic
counting law and proves its local assertions directly. Identifying the
resulting Laplace product with a reciprocal completed L-function requires
the stated additional factorization hypotheses. The tensor proof lists its
classical inputs explicitly and re-proves the field extension used here.

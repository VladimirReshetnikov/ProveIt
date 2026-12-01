# Source and novelty audit

Access date: December 1, 2026. The specified GitHub repositories were inspected through the GitHub connector. The IDs below are Git **blob** IDs returned by the source retrievals, not commit IDs. The paths are relative to each repository. The paper contains direct source links and a bibliography. The user requested accepting all claimed results as correct; no upstream formal proof was rebuilt or independently audited in its entirety.

## Anthropic — https://github.com/anthropics/formal-math

| Path | Blob SHA | Use |
|---|---|---|
| README.md | 3f0629d9ea71b866bfb52913c78a0309cddea0b1 | Catalogue |
| vp-vnp/README.md | 20bb96a82948c9e04ebba09a7b3ee46929cbda8b | Scope |
| vp-vnp/Statement.lean | e64db90a929defe35d5b76d6eaa9bc0c87843ad3 | MainTheorem and MainTheoremApprox: weaker exact and Laurent approximation bound |
| vp-vnp/Challenge.lean | 4bdf5196eb3660e259f858954f2d4e6c89ce1adb | Statement interface |
| eth/README.md | 0b3dcf4a858ff802b3275fc5999ffb134c74de60 | Scope |
| eth/MainResults.lean | 1c62a550fa1e4cbec65bb7112f92ad67589afddc | Optional integer evaluation via fixed-width CNF counting |

The Hamiltonian-cycle result applies over all fields. The permanent result excludes characteristic two and is not used. The manuscript's approximating-circuit notion is Laurent-series approximation; we do not attribute the stronger Zariski truncation theorem to this Lean statement.

## OpenAI — https://github.com/openai/math

| Path | Blob SHA | Use |
|---|---|---|
| README.md | 9dc39b832c0b6d9416c18a9c8d396bcda80ce351 | Catalogue/scope |
| CONTENTS.md | 7d4a8770643439016a70f23a4524d0ebacc78900 | Family 178, explicit Ramanujan graphs |

Directory `preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/`:

| Path within directory | Blob SHA | Use |
|---|---|---|
| README.md | a976c1c31cd7835493776fdc91e6a9b9cf07eb32 | Formalization scope |
| build/intro.tex | aaa49120b69783ddff944ded9fffe7cd30ec64d2 | Theorem 1.1; quantitative degree-component Zariski border bound |
| build/model.tex | 386fe6f819bfda46dec71f34f2e6cdfb32f9912b | Circuit model |
| build/border.tex | d60b19b03e063a38579209281d02186cd0053837 | Border model |

The strong bound is a manuscript-level claim. The README describes narrower Lean coverage (eventual superpolynomial exact lower bounds). Family 178's constructor is imported from the catalogue claim, not reimplemented or verified. Attempting to obtain its Lean documentation returned not found; this note does not assert that the constructor has a formal proof.

## AxiomMath — https://github.com/AxiomMath/erh-totally-real

README.md, blob `45d32957cf2ea12564176713cbfa745dd514d4a5`. Surveyed; no ERH statement is logically used. The decision to pursue algebraic complexity rather than analytic number theory is a scope choice made for this research note.

## ProveIt — https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming

The directory listing and selected ZIP central directories and README texts were inspected. This is a targeted comparison, not an exhaustive examination of every archive's mathematical proof.

| Archive | Blob SHA | Scope |
|---|---|---|
| logarithmic_girth_hardcore_circuits.zip | fc84e95ab470681660a8e191fbdeb35bcd58d7ac | Closest: specially constructed high-girth cubic bipartite hosts, vertex-weight hard-core polynomial and fast numerical evaluation |
| local_inference_hardness_2026-11-30.zip | 972917547de37858b34f782833f7c11546ad8da2 | README comparison |
| geometric_sdp_lower_bounds.zip | 212dcf5c7f01232c8e3680dfbf7606e499897586 | README comparison |
| polynomial_gibbs_trace_2026-11-30.zip | 93fa9f04ec1e3bd3b6b6316b66bbc800ac58b2a6 | README comparison |
| checkerboard-permanent.zip | 45278ae0baa43a45b67375929249292433edae00 | README comparison |
| ising_locality_and_smooth_volume_2026-11-30.zip | 08d24be7556cb7bf9c8c923d783d63ad27b65556 | README comparison |
| ai_math_research_extensions_2026-12-01.zip | 2031f0532d1e4c4c20e86c8805bc634c5029d008 | Central directory only |

Our cut-polynomial construction is not the hard-core construction. It applies to all graphs with polynomially large clique minors, not only specially engineered graphs. The extension-field evaluations are in logarithmic space, not merely subexponential time. No incoming theorem is imported as a premise. The public repository was not edited.

## Earlier literature and mathematical scope

- P. Bürgisser, *On the structure of Valiant's complexity classes* (1999), Section 6: complete-graph cut enumerators already have the separation between easy point evaluation and conditionally hard algebraic complexity. https://emis.de/ft/51738
- Alon–Seymour–Thomas, *A separator theorem for nonplanar graphs* (1990): classical excluded-clique-minor separator theorem. A 2/3-balanced separator suffices, with one further application to any component larger than N/2.
- Reingold, *Undirected connectivity in log-space* (2008): deterministic logspace connectivity. https://doi.org/10.1145/1391289.1391291

Targeted searches for cut enumerator circuit complexity, expander lower bounds and simultaneous finite-extension evaluation did not reveal the exact combined theorem. This does not establish historical novelty. The independently derived part is the parsimonious integer tour-energy identity, characteristic-safe truncated root, transfer in the three specified circuit models, and their combination with graph separators and simultaneous field collapse. The novelty claim is deliberately limited to a candidate contribution; no claim to have settled another named open problem is made.

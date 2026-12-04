# Source and novelty audit

This audit accompanies the ResidualRope research proposal. It distinguishes the proposed operation contract from established ingredients. A targeted literature search found no exact match for the full contract; it does not establish historical priority or a universal best-known bound.

## What is being proposed

For a fixed finite family of erasing sequential transductions, closed under composition and residuals, and with permutation residual transitions, retain a balanced rope for every family image. A global transformation follows one edge in a precomputed immutable control graph. The resulting output is immediately an ordinary editable persistent sequence. Split, concatenation, and edits are bounded by current word length, including after severe erasure.

The principal technical step is the **inverse-residual split rule**. If `w = P Q`, then `f(w) = f(P) residual_P(f)(Q)`. Splitting each image at the cached length `|f(P)|`, then inverting the residual permutation, recovers all images of `Q` without reconstructing a discarded source.

## Primary literature examined

| Source | Established ingredient | Boundary of the ResidualRope claim |
| --- | --- | --- |
| Ralf Hinze and Ross Paterson, *Finger trees: a simple general-purpose data structure*, Journal of Functional Programming 16(2), 2006, pp. 197–217. [Author page](https://www.staff.city.ac.uk/~ross/papers/FingerTree.html) | Persistent measured sequences and monoidal annotations. | Finite-state length/transition summaries are an instance of existing measurement machinery. The proposed addition is an editable output after a stateful erasing transformation. |
| Alberto Bertoni, Christian Choffrut, and Roberto Radicioni, *Literal Shuffle of Compressed Words*, TCS 2008, pp. 87–100. [DOI](https://doi.org/10.1007/978-0-387-09680-3_6) | Transducing an SLP by constructing all-state images of grammar variables. | The all-state concatenation formula is established. ResidualRope adds inverse-residual splitting, output-length-balanced images, and the online operation interface. |
| Mikolaj Bojanczyk and Markus Lohrey, *Transducers on Compressed Strings*, ICALP 2026, Article 170. [Full text](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.170/LIPIcs.ICALP.2026.170.html) | Polynomial-time compressed evaluation for rational and regular transductions. | Compatibility with compression does not itself give constant-time transformation followed by edits bounded by the new output length. |
| Pierre Bourhis, Florent Capelli, Stefan Mengel, and Cristian Riveros, *Dynamic Direct Access of MSO Query Evaluation over Strings*, ICDT 2025, Article 26. [Paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICDT.2025.26) | Regular/MSO query evaluation under string edits, with AVL semigroup summaries and direct access to query answers. | The examined interface updates the input and queries its answers. It does not offer the proposed operation of replacing the input with its filtered output in constant time. |
| Pawel Gawrychowski, Adam Karczmarz, Tomasz Kociumaka, Jakub Lacki, and Piotr Sankowski, *Optimal Dynamic Strings*, SODA 2018. [Author preprint](https://arxiv.org/abs/1511.02612) | Persistent concatenation/splitting and efficient exact equality, lexicographic comparison, and LCP. | ResidualRope does not improve those comparison bounds. Its additional primitive is a registered stateful transformation. |

The 2025 MSO paper also cites Markus L. Schmid and Nicole Schweikardt, *Query Evaluation over SLP-Represented Document Databases with Complex Document Editing*, PODS 2022, pp. 79–89, [DOI](https://doi.org/10.1145/3517804.3524158), as a persistent document-editing predecessor. Its bibliographic record and author listing were verified; its full publisher text was not accessible in this review. We therefore make no comprehensive priority claim over that literature.

## Repository-relative scope

The reviewed source snapshots are pinned below. The research date is December 3, 2026 in the user's Pacific time zone; the ProveIt snapshot's UTC timestamp falls on December 4.

| Repository | Pinned revision | Material examined |
| --- | --- | --- |
| Durable7 | `6ca5902dba08d1b8eab5892274f8fcdf875ca73c` | [Contextual Rank Sequence proposal](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/contextual-rank-sequence-2026-07-25.md) and [Python implementation](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/contextual_rank_sequence.py), together with the collection catalog and related proposals. |
| ProveIt | `080019946c7fbda1ad0ad6fb81b1fda2da331afd` | [Design catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/080019946c7fbda1ad0ad6fb81b1fda2da331afd/docs/design/README.md) and the actual paper inside [prism_sequences_research_artifact.zip](https://github.com/VladimirReshetnikov/ProveIt/blob/080019946c7fbda1ad0ad6fb81b1fda2da331afd/docs/design/prism_sequences_research_artifact.zip). |

The Prism archive member examined was `prism_sequence/paper/prism_sequences.tex`. The archive's Git blob is `6810375fffb7b30c6dc8d7cd7bb48df8ee220895`; the paper member's SHA-256 is `f171d7c5cc9cd5849dabce30b0429d802a0f000de13d69c872ebe39b00a9fd0a`. No source files from the reviewed repositories are redistributed in this artifact.

* Contextual rank/select counts or locates finite-state events in a retained source. The new contract makes the transformed output itself the word that later edits address.
* Letterwise projection satisfies `f(uv) = f(u) f(v)`, with no prefix-dependent residual. The parity-marker example has nontrivial residual transitions: a marker swaps the two filtering contexts. It is therefore not merely a letterwise projection.
* An acted measured sequence supplies lazy actions when the action is compatible with its representation. ResidualRope supplies a particular representation and split rule for a restricted family of stateful erasing actions.

These comparisons concern stated interfaces. They are not claims that all competing implementations must scan an entire source, nor that no alternative augmentation could attain the same bound.

**Matching specialized construction.** Enriching Prism with prefix-parity labels, suffix relabeling after control edits, and label resetting after extraction can match the small parity example's asymptotics. The paper explicitly acknowledges this. ResidualRope's proposed contribution is the generic residual-family compiler, its explicit quadratic action-count overhead, its suffix-image recovery rule, and its constant-pointer action graph with current-output reachability.

The paper also proves a restricted representation lower bound: with `r` permutation modes and a half-sized accepting set, an explicit per-token context category that determines all starting-state selection decisions needs at least `binomial(r, floor(r/2))` possible labels. The new compiler instead uses `r+3` action indices. This bound concerns explicit category alphabets; it does not apply to compact membership vectors or similarly strengthened Prism implementations.

## Exact restrictions and comparisons

1. The family is fixed and compiled before constructing words. A new arbitrary callback or a transducer supplied at query time is not a constant-time operation.
2. Transitions emit at most one symbol or the empty string, and there is no terminal output. The residual action must be bijective on the registered family. General lexers, parsers, and automata with resetting or merging states need not satisfy this restriction.
3. Each image is independently balanced. Merely retaining a filtered view of an old input tree does not establish a height bound in the current output length.
4. The claimed strict asymptotic improvement is against the named **scan/filter/rebuild** implementation for the same registered transformations. That implementation takes linear time; ResidualRope follows one precomputed pointer. This comparison is not a general lower bound against all previous data structures.
5. The new algorithms and proofs are unconditional. They use no imported fast matrix-multiplication result and no probabilistic equality fingerprint.

## Reachable-space audit

The implementation uses one control record `V_f` per family function, storing only the root for `f(w)` and edges `next[g] = V_(g compose f)`. The temporary construction arrays are not retained. From a current record `V_h`, all reachable records lie in the left ideal `Fh`; their roots represent `g(h(w))` and are no longer than the current word.

For `q` functions and current length `n`, at most `q` control records, `q^2` control links, and `q` ordinary image ropes are reachable. Ordinary rope nodes contain only children, one atomic token where appropriate, and `O(q)` numeric summaries. The current root therefore reaches `O(q^2(n+1))` words. The code's policy/counter arena retains no rope roots. Historical roots deliberately retained by the caller have their own reachability costs.

The control graph can have cycles, so physical reclamation requires tracing or cycle-aware garbage collection. The stated operation bounds exclude immediate reclamation work. Reachable storage and total allocated-but-not-yet-collected storage are different quantities.

## Status of evidence

The paper's algebraic proof establishes correctness and asymptotic bounds for the specified model. `code/certify_family.py` checks all defining finite equations for the supplied five-action parity family: 125 monoid-associativity triples, both identity laws, the two symbol-class residual permutations, and all 50 one-symbol output/derivative composition cases. The machine-readable result is `results/parity_family_certificate.json`. These local equations, with the stated empty-output/no-terminal-output model, imply composition and invertible prefix residuals for all finite words by induction. The payload class is parametric because the implementation only distinguishes the marker singleton and otherwise forwards atomic payloads unchanged.

The reference implementation and independent differential/operation-count tests provide additional evidence. They do not establish every semantic law for an arbitrary user-supplied family, and they do not certify publication novelty.

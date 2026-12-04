# Adversarial review: persistent parameterized substring equality

Reviewed 2026-12-03 (client date). This is a research note, not a priority certificate.

## Finding

I found no primary source claiming the complete proposed contract: arbitrary substitutions in any retained fixed-length version, arbitrary cross-version substring equality under bijective renaming, alphabet-independent polylogarithmic update and query bounds, plus a deterministic negative certificate. The absence of a search hit is not proof of novelty. The safe contribution claim is a new synthesis/reduction with proved bounds relative to explicitly described baselines; avoid a worldwide first or best-known claim.

The mathematical core passes review: a substitution changes at most the predecessor entries at the edited position, the next old-symbol occurrence, and the next new-symbol occurrence. For a window [l,r), clipped predecessor distances are exactly (i-prev[i]) when prev[i]>=l, otherwise zero. Therefore its fingerprint is one weighted orthogonal range sum plus the static-symbol channel.

## Closest primary references and scope

1. Brenda S. Baker, Parameterized Pattern Matching: Algorithms and Applications, Journal of Computer and System Sciences 52(1), 28–42 (1996), DOI 10.1006/jcss.1996.0003. Predecessor encoding also appears in her earlier STOC work. The predecessor representation and its completeness for bijective renaming are classical. A current primary paper explicitly attributes these facts to Baker: https://drops.dagstuhl.de/storage/00lipics/lipics-vol369-cpm2026/html/LIPIcs.CPM.2026.36/LIPIcs.CPM.2026.36.html, introduction lines 38-42. Do not claim the encoding itself as new.

2. Markus Jalsenius, Benny Porat, Benjamin Sach, *Parameterized Matching in the Streaming Model*, STACS 2013, pp. 400-411, DOI 10.4230/LIPIcs.STACS.2013.400. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2013.400 ; https://arxiv.org/abs/1109.5269 . This already fingerprints predecessor strings and repairs rolling windows. Its contract is a fixed pattern versus the last m stream symbols, with no arbitrary old-text substitutions or arbitrary historical substring pairs. Note that an early preprint had different author metadata; use the final STACS author list above.

3. Arnab Ganguly, Wing-Kai Hon, Rahul Shah, *A Framework for Dynamic Parameterized Dictionary Matching*, SWAT 2016, 10:1-10:14, DOI 10.4230/LIPIcs.SWAT.2016.10. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SWAT.2016.10 . The advertised updates insert/delete entire patterns; search scans a supplied text in O(|T| log^2 n+occ), and pattern update is O(|P| polylog n). This is not dynamic substitution in an indexed text. The abstract precisely lists this contract.

4. Amihood Amir, Eitan Kondratovsky, *Towards a real time algorithm for parameterized longest common prefix computation*, Theoretical Computer Science 852 (2021), pp. 132-137, DOI 10.1016/j.tcs.2020.11.023. https://www.sciencedirect.com/science/article/pii/S0304397520306642 . Its abstract gives online p-suffix tree construction in O(log n) worst-case time per input symbol, using a pLCP relationship between following suffixes. This is online appending, not arbitrary substitutions in retained versions.

5. Moshe Lewenstein, Ely Porat, *Set Parameterized Matching via Multi-Layer Hashing*, CPM 2026, DOI 10.4230/LIPIcs.CPM.2026.36; arXiv:2605.00566. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CPM.2026.36 ; full HTML above. This generalizes symbols to sets and gives a linear static pattern-search algorithm with hash repairs as a window moves. Its use of "dynamic" describes window-dependent encodings. It does not provide arbitrary text-substitution operations. Include this current paper so fingerprinting under moving renaming boundaries is not represented as a new general idea.

6. Taiki Kaneda, Hiroki Arimura, Shunsuke Inenaga, *Fully Persistent Dynamic LCE via AVL Trees and AVL Grammars*, SPIRE 2026; https://arxiv.org/abs/2607.01580 . Abstract: ordinary-string split/concatenate/single-character update O(log n) worst case, equality O(log n) and LCE O(log n+log^2 ell) w.h.p.; O(log n) permanent nodes per update. This supplies ordinary persistent string machinery, not renaming equality. Applying ordinary hashes to the unmodified global predecessor array is insufficient because each query left boundary zeroes a different set of entries.

7. *Logarithmic-Time Internal Pattern Matching Queries in Compressed and Dynamic Texts*, Theory of Computing Systems (2026), DOI 10.1007/s00224-026-10266-x. https://doi.org/10.1007/s00224-026-10266-x . The dynamic version extends fully persistent ordinary dynamic strings of Gawrychowski et al.; it is ordinary internal pattern matching, not Baker-style parameterized matching.

8. *Dynamic Data Structures for Parameterized String Problems*, STACS 2023, DOI 10.4230/LIPIcs.STACS.2023.50. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2023.50 . This is parameterized complexity (closest string, bounded edit distance, disjoint factors), not equivalence under renaming. Do not confuse the two uses of "parameterized."

9. Codeforces official problem 985F, *Isomorphic Strings*: https://codeforces.com/problemset/problem/985/F . It asks arbitrary substring-renaming equality on one static lowercase string. Per-symbol hash methods are long familiar in programming practice. This supports being modest about novelty; the new contract must highlight substitutions, full persistence, and absence of a linear alphabet factor.

## Proof/model caveats

- Initial O(n log n) space requires inner balanced BSTs over occupied predecessor keys. A segment tree of implicit coordinate segment trees can retain O(n log^2 n) nodes. Do not give the former bound for the latter implementation. Each nonnegative predecessor position has at most one next occurrence, so occupied predecessor keys are unique globally; an inner BST has at most one entry per contributing position.
- The alphabet-independent bound counts O(1)-word token identities/comparisons, not reading arbitrarily long identifier strings for free. Token interning or string-comparison cost must be stated separately.
- Static-token encoding must be injective and disjoint from parameter codes (or use a separate kind channel). If an unbounded online sequence can introduce arbitrarily many static IDs, a fixed finite field cannot remain injective without an explicit universe/horizon assumption.
- The fixed-position operation contract matters. Insertions/deletions or splices shift distances and exponents and are not obtained by the same three-entry update argument.
- Equal fingerprints are probabilistic. Unequal fingerprints are certain nonmatches. A deterministic certificate can be found by bisecting an unequal difference while keeping the original clipping thresholds l_A and l_B fixed. Never recompute a fresh window encoding for the right half.
- At a differing parameter-code position, treat distance 0 as infinity and select the smaller positive predecessor distance from the two sides. The corresponding pair is equal on that side and unequal on the other. This yields a semantic pair obstruction without needing the disagreement to be the first mismatch.
- The witness recursion is deterministic even when collisions exist, because if a parent difference is nonzero then at least one child difference is nonzero. pLCE, by contrast, remains probabilistic.
- Check lengths explicitly: all-distinct parameter strings of every length have zero predecessor fingerprint.
- For adaptive clients, a first-error transcript argument is valid when queries reveal only semantic answers and random seeds/fingerprints remain hidden. A public/fixed hash base plus chosen adversarial inputs is not covered by the standard random-base guarantee.
- If the prototype exposes hashes for debugging, describe the default adversary model as fixed/nonadaptive sequences, or separate the private query API from diagnostics.
- Full persistence is earned by worst-case path copying; no ephemeral amortized potential is reused across branches.

## Comparative claim that is defensible

Against direct per-query renaming-map construction, queries drop from Theta(m) to O(log^2 n) with polylogarithmic maintenance. Against a straightforward per-symbol occurrence-fingerprint index, the query no longer has a factor equal to the number of distinct symbols considered. This is a genuine asymptotic gain when that number grows faster than log n, but not a blanket improvement for fixed small alphabets. Static parameterized suffix indexes can have better queries and solve a different update contract; do not claim to dominate them.

## Search coverage

Queries included: dynamic parameterized/parameterised matching; parameterized matching dynamic text; parameterized matching symbol substitutions; parameterized matching substitution updates; dynamic parameterized longest common prefix; parameterized LCE dynamic; parameterized substring equality; dynamic isomorphic substrings; string isomorphism dynamic algorithm; parameterized matching orthogonal; parameterized matching range hashing; parameterized matching persistent. Results were checked against the primary abstracts/full papers above. No exact-contract predecessor was located, but this is a bounded search.

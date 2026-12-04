# BitAtlas: prior-art audit and claim boundaries

Research date: 2026-12-03 (user-local date). This note is an internal research artifact for the accompanying paper. It records sources inspected through primary publication pages, author-hosted papers, and original software documentation. The literature search is substantial enough to identify direct antecedents; it is not an exhaustive novelty certification.

## Recommended contribution statement

BitAtlas is an implementation and analysis of an edit-sensitive persistent set of variable-length bitvectors. It combines a length-canonical, hash-consed dyadic word DAG with a canonical randomized set of atom identifiers. Its practical contribution is that small payload edits remain small when the edited values become set keys: changing one bit and replacing one member avoids materializing and rehashing the whole vector. Its set-algebra analysis inherits canonical-treap results rather than claiming a new generic set-union theorem.

The two-level pattern itself is not new. Filliâtre and Conchon explicitly construct sets and maps of hash-consed structured values by ordering their unique tags. The dyadic bitvector specialization, complete API, proofs of normalization and persistence, collision-safe implementation, and reproducible comparison to the inspected Durable7 operations may be presented as this work's concrete contribution. No evidence found warrants calling BitAtlas globally optimal or the first canonical persistent set.

## Closest primary sources

### Hash-consed structured values used as keys

Jean-Christophe Filliâtre and Sylvain Conchon, **Type-Safe Modular Hash-Consing**, ACM SIGPLAN Workshop on ML, 2006, pp. 12–19.

- Author-hosted paper: <https://usr.lmf.cnrs.fr/~jcf/publis/hash-consing2.pdf>
- Conference abstract: <https://gallium.inria.fr/ml2006/accepted/5.html>
- Author's original software: <https://usr.lmf.cnrs.fr/~jcf/software.en.html>

Section 2.2 uses exact unique integer tags for hash-consed terms, orders terms by tags, and constructs balanced-tree sets/maps. It then describes specialized Patricia sets/maps over these values. This directly precedes BitAtlas's payload-to-atom-to-set architecture. The paper also separates semantic equality from hash values and discusses weak tables and collection of unreachable terms. Cite it prominently, not only in a generic background paragraph.

### Canonical sets, exact equality, and overlap-sensitive merge

Olle Liljenzin, **Confluently Persistent Sets and Maps**, arXiv:1301.3388, 2013.

- <https://arxiv.org/abs/1301.3388>
- <https://arxiv.org/pdf/1301.3388>

Canonical treaps use key-dependent priorities plus hash-consing. Set operations skip physically equal subtrees. The paper gives expected merge/meld bounds in the number of differences/modifications, with an explicit unique representation and constant-time equality. It assumes constant-cost atom processing. BitAtlas's payload layer supplies that atom interface after admission; the resulting composition should be acknowledged as such. Independently verify the exact q-dependent theorem for the implemented recursion instead of blindly substituting parameters into the paper's informal asymptotic notation.

Rajamani Sundar and Robert E. Tarjan, **Unique Binary-Search-Tree Representations and Equality Testing of Sets and Sequences**, SIAM Journal on Computing 23(1), 1994, pp. 24–44.

- <https://doi.org/10.1137/S0097539790189733>
- Institutional bibliographic page: <https://collaborate.princeton.edu/en/publications/unique-binary-search-tree-representations-and-equality-testing-of-2/>

This is an earlier foundational reference for unique set representations and constant-time equality across a dynamic collection of sets and sequences. The set-equality structure has logarithmic amortized update cost measured against total update history. Avoid suggesting constant-time exact equality of persistent sets began with BitAtlas.

### More capable persistent string structures

Paweł Gawrychowski, Adam Karczmarz, Tomasz Kociumaka, Jakub Łącki, and Piotr Sankowski, **Optimal Dynamic Strings**, SODA 2018.

- Primary publication page: <https://research.google/pubs/optimal-dynamic-strings/>
- Author-hosted paper: <https://www.mimuw.edu.pl/~kociumaka/files/soda2018.pdf>

Supports persistent concatenation and splitting in logarithmic time with high probability, and exact LCP/lexicographic queries in constant worst-case time after processing. BitAtlas's simple dyadic representation is substantially easier to implement but should not be described as the strongest known dynamic-string interface. In particular, a raw input inspection lower bound does not apply to already registered string handles.

Hans-J. Boehm, Russ Atkinson, and Michael Plass, **Ropes: an Alternative to Strings**, Software—Practice and Experience 25(12), 1995, pp. 1315–1330.

- Paper copy: <https://www.cs.tufts.edu/comp/150FP/archive/hans-boehm/ropes.pdf>

Immutable strings with shared tree structure and efficient edits are established. Ordinary rope shape need not be content canonical; dyadic normalization removes that particular difficulty for fixed-position bit updates but sacrifices flexible concatenation/splitting performance. Attribute payload path copying to this broader tradition.

Kragen Javier Sitaker, **Ropes with constant-time concatenation and equality comparisons with monoidal hash consing**, author note, 2021-07-27.

- <https://dernocua.github.io/notes/hash-consing-ropes.html>

This author proposal explicitly connects hash-consed strings, constant-time identities, and associative indexing. It is useful evidence of conceptual prior art, not a peer-reviewed source for BitAtlas's complexity theorem. Its treatment of arbitrary rope association is more complicated than fixed dyadic blocks.

### Canonical Merkle structures are related but have different equality contracts

Alex Auvolat and François Taïani, **Merkle Search Trees: Efficient State-Based CRDTs in Open Networks**, SRDS 2019, pp. 221–230.

- Author-deposited paper: <https://zenodo.org/records/3935655/files/article.pdf>
- DOI: <https://doi.org/10.1109/SRDS47363.2019.00032>

Merkle search trees combine deterministic shape, ordering, and content-directed synchronization. BitAtlas's intern-table equality is exact within one arena because descriptors are checked; treating a cryptographic digest as an equality witness would instead introduce a collision assumption. BitAtlas IDs are neither cross-process content hashes nor stable serialization identities.

## Set-algebra and trie comparisons

Chris Okasaki and Andy Gill, **Fast Mergeable Integer Maps**, ML Workshop, 1998, pp. 77–86.

- Author-hosted publication page: <https://ku-fpg.github.io/papers/Okasaki-98-IntMap/>

Functional Patricia maps and structural merging are established. The current OCaml Patricia library has canonical/hash-consed variants and equality shortcuts:

- <https://github.com/codex-semantics-library/patricia-tree>
- <https://ocaml.org/p/patricia-tree/0.15.0/doc/patricia-tree/PatriciaTree/index.html>

That documentation explicitly warns that its displayed log(n) costs assume even distributions of integer keys; the actual height can be min(n,64). Arbitrary-length bitstrings can produce linear-height combs. BitAtlas's separate randomized outer set avoids dependence on this key-trie height, while surrendering natural bitstring-prefix ordering unless separately indexed.

Ankur Dave, Joseph E. Gonzalez, Michael J. Franklin, and Ion Stoica, **Persistent Adaptive Radix Trees: Efficient Fine-Grained Updates to Immutable Data**.

- Author-hosted technical report: <https://ankurdave.com/dl/part-tr.pdf>
- Implementation: <https://github.com/ankurdave/part>

PART already provides immutable radix maps with structural union, intersection, and range scans. Variable-length keys plus path-copy persistence is not a new combination.

Guy E. Blelloch, Daniel Ferizovic, and Yihan Sun, **Just Join for Parallel Ordered Sets**, SPAA 2016, pp. 253–264.

- <https://www.cs.cmu.edu/~yihans/papers/join.pdf>
- DOI: <https://doi.org/10.1145/2935764.2935768>

The standard O(m log(n/m+1)) comparison-model work bound is already achieved by several balanced BST schemes. Comparison lower bounds concern the stated atomic-order model, not shared-root equality, compressed output, or packed-word input processing.

Erik D. Demaine, Alejandro López-Ortiz, and J. Ian Munro, **Adaptive Set Intersections, Unions, and Differences**, SODA 2000, pp. 743–752.

- <https://erikdemaine.org/papers/SODA2000/>
- <https://cs.uwaterloo.ca/~alopez-o/files/ASIUaD_2000.pdf>

Instance-sensitive certificate analyses have a long history. Do not call an arbitrary visited-frontier parameter a new universal instance-optimality result.

Diego Arroyuelo and Juan Pablo Castillo, **Trie-Compressed Adaptive Set Intersection**, CPM 2023, article 1, pp. 1–19.

- <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CPM.2023.1>

Gives compressed integer-set intersection with adaptive O(k delta log(u/delta)) time. A 2026 TODS extension with José M. Cazorla, DOI 10.1145/3812648, exists; the publisher full text was not accessible in this audit, so no detailed theorem from that extension is used here.

## Exact claim boundaries for the proposed BitAtlas API

Let M=ceil(L/w). Under expected O(1) collision-safe descriptor interning and independent random treap priorities:

- Raw admission: O(1+M) expected, including reading and normalizing the final partial word. This is input-optimal in a raw-word inspection model, not for already known handles or a compressed input description.
- One-bit persistent edit: O(log(2+M)) expected dyadic-node work, a standard path-copy consequence. It need not be optimal among all representations.
- Replace a present member after one-bit editing: O(log(2+M)+log(2+n)) expected. This is the clearest end-to-end improvement over flat immutable keys that must copy/scan all M words for the replacement.
- Insert, erase, lookup by a registered atom: O(log(2+n)) expected. These bounds exclude first admission of raw data.
- Set equality: O(1) exactly within a common arena. Cross-arena equality needs import or explicit content comparison.
- Set algebra: cite the canonical-treap lineage and prove the actual implementation's q-bound. Handle q=0 separately. Never replace the randomness assumption with an unsupported claim about a fixed hash behaving randomly.
- Enumeration is in atom-ID order unless the implementation specifically indexes lexicographic bit order. Rank/select by atom ID are not lexicographic rank/select.
- Arena memory includes all retained interned descriptors and cache entries. If no collection is implemented, the space bound is cumulative, not live-data-only.

## A useful optional extension: two-level bulk patching

For r selected existing members, let M_i be their word counts and let k_i be the number of supplied distinct changed-word positions. A batch path-copy traversal visits O(1+k_i log(1+M_i/k_i)) dyadic nodes for each payload. Build sets of old and new handles, then bulk-delete and union them. This exposes both payload edit locality and set difference locality.

With already ordered handle batches (or with their sorting costs included), the derived bound is

    O(r log(1+n/r) + sum_i [1+k_i log(1+M_i/k_i)])

expected, subject to canonical-treap assumptions. Duplicate new values collapse by ordinary set semantics. Without sorted batches, include O(r log r), or explicitly use a justified integer-sorting/bulk-builder bound. This is a useful composition theorem; no first-in-literature claim is established.

A matching Omega(k log(M/k)) fresh-node lower bound is valid for carefully chosen cold-result updates in the fixed canonical binary dyadic representation. It is not a lower bound for arbitrary persistent bitvector data structures, memoized transitions, or results already interned.

## Suggested bibliography entries

```bibtex
@inproceedings{filliatreConchon2006,
  author={Jean-Christophe Filli{\^a}tre and Sylvain Conchon},
  title={Type-Safe Modular Hash-Consing},
  booktitle={ACM SIGPLAN Workshop on ML}, year={2006}, pages={12--19},
  url={https://usr.lmf.cnrs.fr/~jcf/publis/hash-consing2.pdf}}
@article{liljenzin2013,
  author={Olle Liljenzin}, title={Confluently Persistent Sets and Maps},
  journal={arXiv preprint arXiv:1301.3388}, year={2013},
  url={https://arxiv.org/abs/1301.3388}}
@article{sundarTarjan1994,
  author={Rajamani Sundar and Robert E. Tarjan},
  title={Unique Binary-Search-Tree Representations and Equality Testing of Sets and Sequences},
  journal={SIAM Journal on Computing}, volume={23}, number={1},
  pages={24--44}, year={1994}, doi={10.1137/S0097539790189733}}
@inproceedings{gawrychowskiEtAl2018,
  author={Pawe{\l} Gawrychowski and Adam Karczmarz and Tomasz Kociumaka and Jakub {\L}{\k a}cki and Piotr Sankowski},
  title={Optimal Dynamic Strings}, booktitle={SODA}, year={2018},
  url={https://www.mimuw.edu.pl/~kociumaka/files/soda2018.pdf}}
@article{boehmAtkinsonPlass1995,
  author={Hans-J. Boehm and Russ Atkinson and Michael Plass},
  title={Ropes: an Alternative to Strings},
  journal={Software---Practice and Experience}, volume={25}, number={12},
  pages={1315--1330}, year={1995}}
@inproceedings{blellochFerizovicSun2016,
  author={Guy E. Blelloch and Daniel Ferizovic and Yihan Sun},
  title={Just Join for Parallel Ordered Sets}, booktitle={SPAA},
  year={2016}, pages={253--264}, doi={10.1145/2935764.2935768}}
@inproceedings{okasakiGill1998,
  author={Chris Okasaki and Andy Gill}, title={Fast Mergeable Integer Maps},
  booktitle={ACM SIGPLAN Workshop on ML}, year={1998}, pages={77--86},
  url={https://ku-fpg.github.io/papers/Okasaki-98-IntMap/}}
@inproceedings{auvolatTaiani2019,
  author={Alex Auvolat and Fran{\c c}ois Ta{\"i}ani},
  title={Merkle Search Trees: Efficient State-Based {CRDTs} in Open Networks},
  booktitle={SRDS}, year={2019}, pages={221--230},
  doi={10.1109/SRDS47363.2019.00032}}
```

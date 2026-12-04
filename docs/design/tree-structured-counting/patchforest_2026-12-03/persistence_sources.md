# Persistence construction and primary-source audit

## Primary dynamic-tree source

Stephen Alstrup, Jacob Holm, Kristian de Lichtenberg, and Mikkel Thorup.
*Maintaining Information in Fully Dynamic Trees with Top Trees*.
ACM Transactions on Algorithms 1(2), 243--264, 2005.
DOI: https://doi.org/10.1145/1103963.1103966

Full paper inspected at:
https://www.cs.uoi.gr/~loukas/courses/grad/Data_Structures_and_Algorithms/papers/p243-alstrup.pdf

Theorem 2.1 (printed page 247, PDF page 5) supplies a linear-space top-tree representation of logarithmic height. Each link, cut, or expose performs O(1) creates/destroys and O(log n) joins/splits; identifying the modifications takes O(log n) time. Section 2.4 describes records with parent, children, boundary vertices, and vertex-to-cluster references. Section 6.3 (printed pages 261--262) explicitly distinguishes the worst-case implementation from the amortized alternative. Select the former for the persistence theorem. A splay implementation and its linear-history amortization are insufficient.

An additional source, useful for implementation context but unnecessary for the black-box theorem:

Renato F. Werneck, *Design and Analysis of Data Structures for Dynamic Trees*, Princeton dissertation, June 2006. Chapter 3 develops a standalone worst-case top-tree implementation. Author copy:
https://renatowerneck.wordpress.com/wp-content/uploads/2016/06/wer06-dissertation.pdf

## Repository source being extended

`docs/design/tree-structured-counting/sparse_tree_inference/overlay_section.tex`
https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/tree-structured-counting/sparse_tree_inference/overlay_section.tex

Inspected blob: `61a15e8b0c276123fd4a10dc8e58d29a596518af`.
Its sparse mutable scenarios have O(k+1) live structural records and O((k+1)d^2) field entries, O(log(k+2)) structural work and joins per edit/query, and O(1) base-path product requests. Its supplied link-cut code is amortized, while the paper invokes the deterministic worst-case top-tree theorem above.

## Generic live-memory persistence lemma

Suppose a deterministic ephemeral algorithm is represented by:

- a fixed number of registers;
- S live address-to-record bindings, each record having a constant number of scalar fields and address fields;
- immutable payload arrays referenced by records; and
- a read-only external base shared by all executions.

Addresses are opaque names. During a single operation let S* bound the maximum number of live bindings, A bound record accesses, W bound record insertions/replacements/deletions, F bound arithmetic or other local work after fetching payload references, and Q bound the total size of newly constructed immutable payloads. Assume the ephemeral bound is worst-case for every valid starting state, not merely amortized along one history.

Replace the mutable memory with a deterministic path-copied AVL dictionary from addresses to immutable records. A version is its dictionary root, fixed registers, and any cached output. Give all executions a monotonically increasing fresh-address allocator. Record deletion removes the binding from that version's dictionary; it does not insert a tombstone or append to a per-version free list. Addresses are never reused.

The simulated operation takes O(1+A log(S*+2)+F+Q) time and allocates O(1+W log(S*+2)+Q) new storage units. The constant includes the new version handle. If initializing and writing the payloads is already included in F, omit the separately displayed Q from the time bound. Its resulting version has O(1+S+P) reachable storage, where P is the total payload size referenced by that live dictionary, in addition to the shared base. Retaining/forking any version takes O(1) time and space.

**Proof.** Each dictionary access follows one AVL search path. Each modifying operation copies and rebalances a path of logarithmic height. Copied dictionary nodes retain references to immutable payloads; they do not duplicate the payload arrays. The dictionary at each simulated step contains exactly the currently live bindings of the ephemeral state: allocation inserts a fresh binding, replacement changes its value, and deletion removes it. This invariant holds inductively even with cycles, backpointers, shared pointers, and unbounded incoming degree, because pointers are address names resolved through the version's dictionary. The original program therefore takes the same decisions and returns the same result from any retained starting state. The worst-case bound applies separately to every branch. The persistent dictionary itself needs no amortization. A version's dictionary contains exactly S nodes, and only its referenced payloads are reachable from those nodes; old deleted records remain reachable solely through other retained versions. Summing the per-access and per-write costs proves the bounds.

The fresh-address allocator is bookkeeping rather than semantic scenario state: changing the numerical names of freshly allocated records preserves the computation. It must be shared across all branches in an arena. A RAM word must fit the largest allocated address, so the word-size assumption includes the total execution length, not just one scenario's k. Search height nevertheless depends on the number of live bindings, not the numerical size of their addresses or total history length. Large immutable matrices use d^2 field words outside the constant-size structural records.

## Instantiation for sparse tree inference

For one changed factor, or a marginal query temporarily retaining at most two sites, S*=O(k+1), A=W=O(log(k+2)), and the number of new cluster tables is O(log(k+2)). Let L=log(k+2), C(d) be a d-by-d multiplication bound, and P(d) the cost of a constant number of static base-path requests (the cited field construction has P(d)=O(sum_{j=1}^d C(j))). Then the generic construction yields:

- time O(P(d)+C(d)L+L^2);
- new structural words O(L^2);
- new field payload words O(d^2 L), including the edited table;
- O((k+1)d^2) reachable space for one live scenario, plus the shared base;
- O(1) fork and cached partition reads.

Temporary queries start a private simulation from the chosen version, retain/expose their query sites there, extract the table, and discard the temporary root. They need not restore mutations into the original version because none occurred there. The operation's temporary allocation is charged at the same bound. Physical reclamation of arbitrarily many discarded historical versions is a separate runtime concern.

For total historical storage, add the allocation bound for every performed edit to the initial shared base, including ancestor edits whose own handles have been dropped, and add the space for retained handles. This is an upper bound; shared objects may reduce the actual total. Do not confuse the O((k+1)d^2) size of an individual version with total historical space.

## Executable scope

`code/persistent_memory.py` implements this address-to-record AVL layer and a one-use transaction facade. Values must be immutable. `code/test_persistent_memory.py` checks branching doubly linked lists against independent Python list models, deletion and restoration of old versions, discarded query simulations, matrix-payload sharing by object identity, sequential insertions, randomized deletions, AVL invariants, and per-operation node-allocation ceilings. A separate star test gives one hub 4,096 incoming records, overwrites that hub on a branch, and verifies branch-specific address resolution without rewriting any incoming record. Results are written to `results/persistent_memory.json`. This code does **not** implement the full worst-case top-tree backend.

The generic persistence transformation is a standard simulation technique, not a priority claim. The proposed data structure's research contribution must be stated at the level of the support-sensitive inference interface, its composition with the static singular-factor path oracle, and its comparison with the cited existing designs.

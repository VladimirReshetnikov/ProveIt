# Independent audit of the persistent construction and tree semantic checker

This audit inspected `code/verify_tree_identity.py`, `compiler.tex`, `introduction.tex`, and `code/persistent_memory.py`. It is a mathematical/code review, not a proof-assistant certification.

## Tree semantic checker

The virtual-tree contraction identity is correctly represented.

- Marking includes the root, every changed unary site, both endpoints of every changed edge, and all queried sites.
- Pairwise LCAs of marked sites suffice to close the virtual vertex set. Nearest retained ancestors give the virtual edges.
- For a retained vertex, H multiplies the current unary by baseline messages of child subtrees containing no retained vertex.
- A virtual edge begins with the current first edge table. Each later baseline B factor absorbs the unary and off-path child messages of exactly its parent along the compressed path. This counts each interior contribution once, without inversion or division.
- Any changed unary in the interior, or any changed later edge, would force another retained vertex and contradict the definition of the virtual edge.
- Reversing depth order is a valid elimination order. The full-tree eliminator and exhaustive assignment oracle provide independent numerical checks.
- Scenario records are immutable tuples. The tests retain old scenarios, and restoration removes a deviation exactly when its canonical stored value equals the baseline.

The reported 840 small branch states, 300 larger branch states, and 3,420 partition/marginal table cases match the loops. Duplicate query sites are deduplicated, so the query contract is a set of up to two sites.

Suggested explicit invariant: test `all(x not in hu for x in leg[:-1])` to cover the first interior vertex too. The existing retained-set construction already implies this, so the missing assertion is not a correctness defect.

All tested prime-field entries are canonical residues. If this checker were exposed as a general API, congruent noncanonical integer representatives should be reduced modulo p before equality-based support counting. This does not affect the recorded finite checks.

## Live-record compiler

The proof is sound under its stated representation:

1. Every reference to changing structural state is a logical address resolved through the current version's AVL root.
2. Record values and matrix payloads already published are transitively immutable.
3. Payload outputs are computed privately and then published as new immutable objects.
4. The persistent dictionary stores only live bindings, rather than tombstones or a history-sized free list.
5. The number of registers is fixed, and address-word size covers the total issued identifiers.
6. Storage reclamation is charged separately.

A matrix payload can be read by a raw pointer after its containing record has been retrieved: it is immutable and carries no hidden mutable state. Consequently its scalar arithmetic need not incur another dictionary lookup per cell. This supports the separated cost `S(d)+C(d)log(k+2)+log^2(k+2)`, rather than multiplying the whole algebraic term by a second logarithm.

The application must establish an O(log(k+2)) bound on *structural record accesses*, with O(1) metadata and payload pointers per contraction cluster. The predecessor's O(C(d)log(k+2)) total arithmetic time, by itself, would not imply that stronger structural statement. A cluster-level adapter and direct read-only base path oracle supply the necessary separation.

Two minor lemma-accounting refinements were communicated to the author:

- Include an additive 1 in time/allocation for a new handle, including an operation with a=p=b=0.
- Clarify that a includes initialization and writing of all b payload cells (or include +b in the time bound). For matrix contraction, b is already dominated by the stated arithmetic work.

No issue was found with pointer cycles, retained old versions, independently branching edits, globally fresh addresses, or queries performed in discarded temporary simulations.

## Executable scope

The semantic tree checker rebuilds virtual trees explicitly. Its operation counts do not establish the fast general-tree bound.

The generic memory executable checks the address-map persistence mechanism. The separate PatchFold executable realizes the path specialization with a disjoint sparse table and a persistent augmented AVL tree. Range queries allocate no persistent AVL nodes, but can allocate temporary summary objects; zero-allocation wording should be avoided.


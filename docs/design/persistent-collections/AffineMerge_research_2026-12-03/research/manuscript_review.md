# Independent final manuscript review

Reviewed on 3 December 2026.

## Scope and outcome

I reviewed the complete `paper.tex` manuscript, the mathematical arguments supporting its stated operation bounds, and the matching reference implementation `src/affinemerge.py`. I also inspected the recorded validation metadata to confirm that the manuscript's test counts match the artifact.

**Outcome:** no concrete mathematical error or implementation-contract mismatch was found in the reviewed version. The result is a defensible proposed data structure with a proved advantage over the specified plain affine positional representation class. The manuscript correctly avoids claiming a universal data-structure lower bound, worldwide historical priority, or unconditional constant-time rational bit arithmetic.

The reviewed source snapshots had these SHA-256 digests:

```
paper.tex
d1023f27c8073222aa9b6e374b0a503f4dbd4d8cadc08603716779080a3e942f

src/affinemerge.py
eb7cafb866249475b5967f7b81ee81c3d186fdfd1bee9d637693a15661384635
```

The paper may undergo subsequent presentational edits; the digests identify the text inspected for this review.

## Mathematical checks

### Descriptor closure and merge costs

The one-new-key merge lemma is correct. Outside the union of old exception keys, choosing the right value can differ from the generic left-default choice only at the single root of the left/base default difference. Identical defaults are treated separately, and nonzero constant differences create no roots. Evaluating the actual descriptor values, including existing overrides, is necessary and is done by the implementation.

The conflict lemma is also correct: if any pair of default affine maps is identical, the generic conflict bit is false. Otherwise it is true outside the roots of the three pairwise differences. Coincident roots, absent anchor values, and roots already overridden by old exceptions are all handled by exact candidate evaluation.

The multiplicity-sensitive E parameter correctly charges a shared exception dictionary each time a common positional region scans it. The three-stream positional refinement has P at least the largest input region count, so enumerating all three trees costs O(P). The constant-number sorted exception/root streams can be merged with simultaneous cursors in O(E+P) arithmetic/comparison work. Occurrence queries account for the final factor L_n. Bottom-up tree construction and prefix-mask construction use O(P) additional work. The resulting O((P+E)L_n) time and O(P+E) fresh-space claims are consistent.

All retained exception keys occur in the global anchor alphabet. Consequently exception arrays have at most n keys; splitting can leave locally inactive keys, which remain charged in E. The proof does not silently identify dictionary sharing with zero traversal cost.

### Exact n/2 separation

For A=(0,t_1,0,t_2,...,0,t_m) with distinct rational t_j>=2, the specified merge yields 1 at each zero and 2t_j at each nonzero entry. An interval containing two nonzero entries contains an intervening zero. Matching those two distinct nonzero entries forces the affine map to have slope 2 and intercept 0, which is incompatible with the required zero-to-one mapping. Every plain affine interval therefore contains at most one nonzero entry, requiring at least m intervals. The m consecutive pairs attain this bound using (2-1/t_j)x+1.

Thus the exact optimum is n/2 regions. AffineMerge's one-region/one-exception representation and one-region/one-deviation conflict mask are correct. Root value 1 is absent from the anchor; root 0 accounts for all nonconflicting coordinates. The O(log n) construction bound applies after the shared preprocessing.

The manuscript correctly limits the lower bound to explicit plain affine positional representations. It does not rule out other conditional or symbolic representations that can also encode this example compactly.

### Equality-guarded affine programs

The generic-path proof is valid for the stated finite expression/conditional language. At each executed equality test, identical affine forms give generic truth; otherwise the test is generically false and can fail to follow that decision only at its one possible root or a previously exceptional input. A branch that is inactive on the generic path can affect the output only at an already recorded candidate value, where the complete original program is evaluated. Therefore unvisited branches do not require unrecorded root sets.

The exceptional-value cardinality bound |K|+t holds, and the fixed-program compilation bound is consistent with a simultaneous input-exception sweep. Boolean outputs have a constant generic value by the same induction. The exclusions of products of two nonconstant values and order predicates are appropriate.

For maximum clarity, the program may be called a **finite acyclic program** or a program **without input-dependent loops**. The expression-based language already implies this interpretation, but such wording prevents confusing t distinct syntactic tests with one equality test evaluated an unbounded number of times in a loop. This is a scope clarification, not a counterexample to the expression theorem proved in the manuscript.

### Guarded calibration

The e+1 exception bound follows from the root of the effective default equalling the sentinel. Constant defaults equal to the sentinel are handled separately. The implementation correctly retains the sentinel branch when the ordinary affine multiplier is zero; it does not incorrectly invoke the unguarded constant-collapse shortcut. Its work is charged to affected regions and their stored exception keys, as the table states.

### Deterministic AVL split/join

The height-sensitive join argument and the split telescoping argument are appropriate. On a split search path, each return join adds one off-path subtree to one of the two result accumulators. An off-path subtree can be shorter than the accumulated fragment by at most a constant; positive height gaps are charged to increases in the accumulator's height. The two accumulators have height bounded by the original tree height. Together with constant work per search-path level, this yields deterministic O(log(r+1)) total work and fresh nodes.

Lazy affine tags are composed and pushed to a constant number of children before restructuring. Nonzero tags preserve tree heights; zero transforms collapse their covered subtree. Splitting a leaf shares its immutable exception array and does not perform a dictionary traversal. Persistence therefore does not rely on an amortization argument that could fail under repeated branching.

### Conflict queries

The occurrence-count identity sums disjoint anchor-value classes and correctly handles default-true masks by subtraction. Prefix rank is O(log(P+1)+s_j L_n), including the s_j=0 constant local computation. Select uses prefix-count upper-bound search to skip zero-mass regions. With s_j>0, the O(L_n) coordinate-search steps each cost O(s_j L_n); with s_j=0, arithmetic selection avoids that search. The uniform O(log(P+1)+s_j L_n^2) table entry is therefore valid. No output-optimal reporting claim is made for the prototype's repeated-select reporter.

## Model and claim boundaries

The theorem uses exact field arithmetic and an exact key order. It remains correct over finite fields, even when the candidate exception set covers the entire anchor alphabet and the generic default is never attained at an actual coordinate. The separation is explicitly over Q, avoiding small-field issues in its choice of distinct t_j.

The arithmetic-operation analysis is separated from rational bit complexity. The manuscript does not claim that arbitrary Fraction operations are actual constant-time machine operations. It states the fixed-alignment/same-anchor restrictions, explains why cheap arbitrary numeric range sums do not follow, and notes that P and E can grow adversarially.

The provisional left-completed merge and explicit conflict mask have a precise scalar specification. The paper does not assert associativity, commutativity, CRDT convergence, application-level invariant preservation, or reconciliation of operation intent. The comparison with existing persistent structures is appropriately scoped, and the prior-art discussion acknowledges affine decision diagrams and established three-way merging.

## Validation limitations

This is an independent mathematical and source-code review. It is **not** a Lean, Rocq, or other proof-assistant formalization; not an exhaustive verification of every possible program execution; and not an empirical study of production workloads. The 15-test record, its dense-oracle traces, and the work-count experiments provide implementation evidence in addition to the paper's proofs. They do not establish historical novelty or prove absence of all implementation defects.

The full arbitrary guarded-program compiler is a theorem-level extension; the artifact implements the specialized guarded affine operation described by its public API. No native Durable7 integration or matching-contract cross-library timing study is asserted.

## Final author response

The suggested clarification was applied: Theorem 10.2 now explicitly says finite acyclic scalar program (without loops). Subsequent changes were presentation only: a dedicated contents page, ragged-right comparison-table cells, and the recorded work-count figure/table. The reviewed proof statements and implementation were otherwise retained. The final build manifest records the delivered paper hash separately from the reviewed-draft hash above.

# Independent mathematical and implementation review of AffineMerge

Reviewed 2026-12-03. This review concerns the exact arithmetic/comparison model and the reference implementation at `affinemerge/src/affinemerge.py`. It is a mathematical/code review, not a formal proof assistant certificate.

## Verdict

The affine-plus-finitely-many-anchor-value-exceptions representation is closed under the specified left-completed three-way merge. The proposed time and new-space bounds are sound with the stated multiplicity-sensitive parameter E, a fixed indexed anchor, and same-coordinate copy operations. The current implementation realizes these restrictions and computes an exact immutable conflict mask. I found no correctness bug in its merge loop, affine tag propagation, AVL operations, or conflict rank/select code during a complete source read.

The strongest defensible asymptotic improvement is an explicit separation from the entire representation class of spatial partitions carrying only ordinary affine transforms of the anchor. It is not a lower bound for every conceivable data structure or every symbolic representation. The contribution should be described as a new design and closure result, with historical priority stated cautiously.

## A representation lower bound

Fix an even n=2m and work over Q. Let

    A[2j] = 0,
    A[2j+1] = j+2,      for 0 <= j < m.

Choose B=A, L=2A, and R=A+1. The scalar merge rule is M=R when L=B and M=L otherwise. Therefore

    M[2j] = 1,
    M[2j+1] = 2(j+2).

AffineMerge represents M with one positional interval and the function

    f(x) = 2x except f(0)=1.

Each input has one interval and no value exceptions. The conflict predicate is true exactly when x is neither 0 nor 1. Since 1 does not occur in this anchor, the conflict mask has one interval, default true, and the single deviation key 0. Its total is m. The merge examines a constant number of algebraic candidates and performs O(log(n+1)) occurrence-index work, after the shared O(n log(n+1)) preprocessing.

Now consider any competing representation that partitions the coordinate domain into contiguous intervals and represents M on each interval J as alpha_J*A+beta_J, without exceptional value cases. Any interval containing two nonzero anchor entries also contains an intervening zero; the two nonzero entries have distinct values t,u. If one affine map represented M there, it would satisfy

    beta=1, alpha*t+1=2t, alpha*u+1=2u.

The last two equations imply alpha=2-1/t=2-1/u, hence t=u, a contradiction. Consequently every valid interval contains at most one of the m nonzero entries, so the representation requires at least m=n/2 intervals. This bound is exact: partition into the m consecutive pairs (0,t), and represent each pair by the line (2-1/t)x+1. Explicitly constructing even an optimal such representation requires exactly m interval records and hence Omega(n) output time.

This witness also explains why using only the two anchor values 0 and 1 would be insufficient: every function on two distinct field values is affine on that support. The distinct positive anchor values in this construction are essential to the separation.

The mask is compressed. Reporting its m conflicting coordinates still requires Omega(m) output time. The theorem accelerates construction of the merged version, conflict counting, and indexed access to the conflict set.

## Closure proof details

On a common positional region, let K be the union of the input exception-key sets and b0,l0,r0 their effective affine defaults.

* If l0=b0 as affine polynomials, outside K the selected output is r0.
* Otherwise outside K the selected output is l0 except possibly at the unique root of l0-b0, if that affine difference has nonzero slope. A nonzero constant difference has no root.

Evaluating all candidates exactly gives an output with at most |K|+1 exceptions. Repeated merging remains in this same class; the base may itself already contain exceptions or be a merged version.

For conflicts, outside K the predicate is that b0,l0,r0 are pairwise unequal. If any two defaults are identical polynomials the generic conflict bit is false. Otherwise it is true except at the roots of their three pairwise differences. There are at most three distinct new roots. Candidate duplication, a root already in K, and overridden exceptional values are handled by exact evaluation, so they do not create special proof cases.

The implementation uses all three roots as a common candidate stream for both the output and mask. This does not weaken the |K|+1 output bound: a candidate arising only from b0=r0 or l0=r0 cannot change the selected generic output unless it also belongs to K or satisfies l0=b0.

## More general equality-program closure

The same algebra extends to a fixed finite scalar program whose numeric operations are affine combinations and whose branches are guarded by equality tests. Inputs are affine functions of one common scalar x outside a finite union E of exceptional keys. Let t be the number of equality tests appearing in the program.

Compute generic affine values through the program, treating an equality of two generic affine expressions as generically true exactly when their coefficients coincide. If they differ and their difference has nonzero slope, record its unique root. Let Z contain all such recorded roots. For conditionals, use the generic branch to compute the generic numeric output. Boolean combinations of tests are harmless.

For every x outside E union Z, induction through the program shows that every generic numeric value and Boolean branch is correct. The output is therefore one generic affine expression with at most |E|+t exceptional values. Evaluating the original scalar program at E union Z produces its exact finite exception dictionary. This statement covers nested equality-dependent conditionals because any earlier nongeneric behavior is already confined to E union Z. A naive compiler for a program of s gates costs O(s(|E|+s) log(n+1)) using ordered input exception dictionaries and the anchor index. For a fixed program this has the same parameterized asymptotic form as the merge.

This extension supports, for example, calibrations that preserve a sentinel value, multiple equality-based special cases, and policies choosing affine combinations of branches. It does not include inequalities or general nonlinear arithmetic. Comparisons such as x<z can select an entire value interval rather than finitely many values, so they need a different representation class.

## Assumptions that must stay explicit

1. Copies use identical source/destination coordinates and the same anchor arena. Reindexing a descriptor generally changes its meaning.
2. E counts stored input exception keys once per common spatial region where they are traversed. Sharing a large dictionary does not make repeated scans free.
3. All retained exception keys are values actually occurring in the anchor. The implementation additionally drops keys absent from the current region during merge. Thus an exception dictionary has at most n keys and its logarithmic lookup fits the claimed log n envelope. Splitting an interval may retain locally inactive keys, which E must still count.
4. The zero multiplier is handled by replacing the covered subtree with a constant. For nonzero multipliers, composing the outer affine frame preserves the exception dictionary and its nonredundancy without visiting its entries.
5. Coefficients and roots use exact field arithmetic. Fraction execution time also depends on numerator/denominator bit lengths, which are not covered by a unit-cost field bound. Floating-point approximate equality is not a drop-in replacement.
6. The left-biased operation records conflicts but is not commutative or a CRDT convergence law. It is a specified state-based merge with an explicit base and deterministic provisional values.
7. Numeric range sums are not cached with O(1) interval split. Such a split may require reweighting all exception values by new occurrence counts, which would change the update complexity.
8. The preprocessing cost and retained anchor index are paid once per anchor family. This is not a sublinear algorithm for reading a new dense input array.

## Implementation observations

* `_merge_region` uses a sorted union of the three exception streams and the constant-size root stream. At a first occurrence of each candidate key it advances every matching input cursor, and then skips duplicate stream entries. This correctly handles shared keys and coincident roots.
* `Function.transformed` composes its two scalar frame parameters rather than stacking wrappers, so read cost does not grow with update history.
* `get` and `segments` compose an ancestor affine map with a child lazy tag in the correct order. Python parallel assignment uses the old scale in the offset expression.
* `_children` pushes a tag before AVL restructuring, preventing it from acting on a subsequently joined sibling. Nonzero internal tags preserve child heights; zero transforms collapse before they reach internal lazy tags.
* `_split` shares immutable templates, including their exception tuples. A tuple lookup costs logarithmic comparisons; new merge templates are built once in sorted order.
* Conflict `rank` handles exact piece boundaries with `bisect_right`. `select` skips repeated prefix totals from zero-mass pieces, and handles a selected all-one zero-exception piece arithmetically.
* `report` correctly repeats `select`; it should not be described as an output-optimal reporting algorithm.

Meaningful edge cases for the test suite are defaults that differ as formulas but agree on the entire finite anchor support; a root overridden by an existing exception; all three pairwise roots coinciding; an affine-zero update after an exceptional merge; long runs of zero-mass mask pieces; repeated merges used as future bases; and negative/rational affine scales.

## Prior work and scope of the literature check

Primary sources located during independent searches:

* Scott Sanner and David McAllester, *Affine Algebraic Decision Diagrams (AADDs) and their Application to Structured Probabilistic Inference*, IJCAI 2005, pp. 1384-1389. https://ijcai.org/proceedings/2005/181 . Affine edge normalization, canonical sharing, and binary Apply operations are old ideas. The present value-exception closure should be positioned separately; affine canonicity by itself would not be a new contribution.
* Paul Tafertshofer and Massoud Pedram, *Factored Edge-Valued Binary Decision Diagrams*, Formal Methods in System Design 10 (1997), pp. 243-270. Primary PDF: https://citeseerx.ist.psu.edu/document?doi=f9f8b1acdaee36797f8c4e895d18eb7a59868119&repid=rep1&type=pdf . This is earlier additive/multiplicative edge-sharing work.
* Hélène Fargier, Pierre Marquis, and Nicolas Schmidt, *Semiring Labelled Decision Diagrams, Revisited: Canonicity and Spatial Efficiency Issues*, IJCAI 2013. https://ijcai.org/proceedings/2013/136 . The paper places AADDs within a broader normalization framework.
* Gowtham Kaki, Swarn Priya, K. C. Sivaramakrishnan, and Suresh Jagannathan, *Mergeable Replicated Data Types*, OOPSLA 2019. https://www.cs.purdue.edu/homes/suresh/papers/oopsla19-mrdt.pdf . Three-way merge semantics and compositional derivation of merge functions are established prior work.
* Vimala Soundarapandian, Adharsh Kamath, Kartik Nagar, and K. C. Sivaramakrishnan, *Certified Mergeable Replicated Data Types*, PLDI 2022. https://arxiv.org/abs/2203.14518 ; DOI 10.1145/3519939.3523735. This work verifies efficient purely functional implementations with three-way merges, rather than claiming merge itself as a new abstraction.
* Olle Liljenzin, *Confluently Persistent Sets and Maps*, arXiv:1301.3388. https://arxiv.org/abs/1301.3388 . Hash-consed treaps, equal-subtree skipping, and conflict-detecting meld are relevant comparators.

Searches combining affine transforms, three-way merge, symbolic arrays, dictionary compression, and value exceptions did not locate this exact representation/closure/query contract. This is evidence from a scoped search, not proof that no equivalent prior method exists. In particular, an appropriately enhanced decision diagram or dictionary-encoded column can potentially incorporate the same certificates. The explicit spatial-affine representation lower bound remains valid independently of historical priority.

# Independent correctness audit

Date: December 3, 2026.

## Status and scope

The design has been reviewed independently at the level of mathematical invariants, update semantics, and comparison complexity. A separate adversarial test suite checks the reference implementation against an independent dense exact-arithmetic oracle. These checks are **not formal verification**, and they do not establish global novelty or production readiness.

The reviewed model has a fixed rooted tree, nonnegative vertex masses, nonnegative edge lengths, ordinary full persistence, point assignments, rooted-subtree scaling by arbitrary nonnegative rational factors including zero, and whole-tree scaling. Exact arithmetic operations are counted separately from their bit complexity. Tree topology changes and confluent subtree grafting are outside this audit.

## Mathematical findings

1. Heavy-first Euler order makes rooted subtrees and individual heavy chains contiguous. A root path has logarithmically many chain intervals. Point assignment is therefore a sequence of chain additions, while rooted-subtree scaling consists of one Euler scaling plus additions along the proper ancestor path.
2. Immutable cores must be distinguished from affine handles. Full-cover transformations preserve core identity; partial updates rebuild boundary ancestors. This is necessary for the proposed comparison bound.
3. Additive tags may appear only on one-chain intervals. Any cross-chain handle has zero additive bias, including after ancestor-tag composition. A comparison of two views of the same cross-chain core is consequently a pure-scale residual and can be aggregated in constant time.
4. Intrinsic cores constructed during a compound update need not be monotone. The sufficient invariant is more precise: a one-chain core exposed in a valid finished version through a positive effective multiplier has monotone intrinsic values. If both multipliers vanish, the residual is constant. If their difference is nonzero, at least one multiplier is positive and supplies the monotonicity certificate. Zero scaling cannot resurrect dependence on the old core.
5. For equal-total measures, the weighted absolute subtree-mass difference is the classical tree transport formula. Comparing normalized versions uses positive root scaling. A zero-total version is a valid stored measure, but has no normalized probability distribution; the reference raises `ValueError` for normalized queries involving it.
6. The sharp comparison bound follows from interval endpoints and strict sign transitions. For any common ancestor and a total of r primitive intervals on the two branch paths, unequal cores lie on endpoint ancestor paths. Only O(r) disjoint shared blocks can contain a strict sign transition. Summing the logarithmic crossing searches over their disjoint lengths gives O(1 + r log(1+n/r)). The algorithm itself does not require an edit log or a common-ancestor lookup. Use O(1) for r=0 and the finite-tree O(n) bound when r>=n.

## Executable checks

Run:

```sh
python3 tests/test_adversarial.py
```

Result for the reviewed implementation: **11 tests passed**. The suite uses its own iterative subtree-sum calculation and exact `fractions.Fraction` arithmetic. It does not call the implementation's segment-tree helpers as an oracle.

The cases cover:

- Scaling a subtree to zero, assigning new mass inside it, repeating nested zero scalings, and regrowing a globally zero version.
- Large subtree multipliers that temporarily reverse the boundary order of subtree masses before proper ancestors are repaired.
- Random branches across many heavy chains, with zeros, fractions, and global normalization.
- A star tree, a chain, a balanced tree, a single vertex, zero-length edges, and a nonzero root with randomly permuted vertex names.
- A 4,097-vertex chain to expose recursive-geometry stack overflow.
- Eighty repetitions of the same edits from an old snapshot; the original and retained descendants remain unchanged, and operation counters remain identical across replays.
- Histories whose updates cancel exactly, even though independently rebuilt equal data need not have equal core identities.
- Equal-total unnormalized transport, rejection of unequal-total unnormalized queries, and the zero-total normalization contract.
- Whole-tree scaling allocating no persistent cores, and comparisons of proportionally scaled versions using one paired-core visit.

The source was also inspected to confirm that comparisons compose ancestor affine tags before evaluating a shared core. This is essential to the positive-multiplier argument above.

## Limits of the evidence

The tests show agreement with the oracle on the tested instances. The asymptotic claim rests on the mathematical proof; finite tests cannot prove it. No compiler-level proof, proof assistant verification, exhaustive search over all finite trees, concurrent-access stress test, or industrial workload evaluation is claimed. The exact Python prototype is a reference implementation and may have high constant factors from rational arithmetic.

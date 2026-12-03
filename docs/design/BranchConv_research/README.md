# BranchConv — fully persistent polynomial-product indexes

**Read `paper.pdf` first (13 pages).** Research note dated 3 December 2026, using the ProveIt theorem catalog including its `web/` directory and the Durable7 design context. No changes to either repository.

## Main result

For two length-n arrays over a field, both updated by coordinate additions or assignments, support arbitrary historical branching and exact product coefficient, interval sum, and bounded-degree weighted interval queries. If two versions share a materialized base, the first operand may come from one and the second from the other.

Given a resumable static convolution kernel costing M(n) ≥ n, and a block length 1 ≤ b ≤ n:

- worst-case update: O(1 + M(n)/b + log(b+1));
- input point read: O(1 + log(b+1));
- coefficient, interval moment, and same-base cross-version query: O(b);
- total allocated cells after u updates: O(M(n) + u(1 + M(n)/b + log(b+1))) in the explicitly specified sparse-allocation RAM model.

Using the accepted OpenAI catalog entry 379.4, balanced worst-case update and query time becomes O_epsilon(sqrt(n) (1+log n)^(1/4+epsilon)), for every epsilon > 0, with a supplied circuit description. This improves the classical FFT rebuilding bound by a logarithmic factor. For polynomially bounded integers, it gives a nonuniform word-RAM version; a separate, much smaller uniform improvement follows from 130.1 in the exact-complex specified-root model. The paper compares explicitly against the 2018 STACS dynamic inner-product algorithm and includes a restricted fresh-circuit/scan lower bound. It does not establish a general lower bound or worldwide priority.

## Files

- `paper.tex`, `paper.pdf`: proof, algorithm, precise assumptions, comparisons, applications and open questions.
- `branchconv.py`: exact reference implementation with persistent AVL trees, resumable jobs, range moments and same-base cross-version queries.
- `verify.py`, `verification.json`: deterministic finite regression tests and actual output.
- `SOURCES.md`: inspected repository links, returned blob identifiers, dependencies and novelty boundary.
- `Makefile`: rebuild commands.
- `BUILD.txt`: compilation and visual review record.
- `SHA256SUMS`: archive integrity checks.

## Reproduction

Python 3.10+ standard library is sufficient to run the tests. A normal pdfLaTeX distribution with AMS, lmodern, booktabs, geometry, enumitem, microtype, hyperref, xcolor and TikZ rebuilds the paper.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

The implementation uses exact integers or modular residues and a schoolbook convolution rebuild. It does **not** implement the imported fast convolution kernels, model every RAM microstep, or provide an empirical speed benchmark. Its tests validate finite semantic identities and the logical rebuild budget (including persistent replay). The new proofs are written mathematical proofs, not Lean proofs or independently refereed results. The stronger bound is conditional and uses nonuniform circuit advice; shared job state is sequential and observationally immutable. It does not imply lock-free concurrency, an efficient floating-point implementation, or a uniform bit-complexity breakthrough. See Sections 2, 6, and 7 of the paper for exact qualifications.

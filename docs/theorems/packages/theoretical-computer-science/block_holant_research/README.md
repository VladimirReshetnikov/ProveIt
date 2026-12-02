# Exact Counting Below the Exponential Scale

**Start with `paper.pdf`.** Research note, 2 December 2026, based on the supplied ProveIt theorem collection.

## Main theorem

Fix a finite label alphabet and a finite number of port types. For a loopless multigraph, allow arbitrary rational matrices on its edges and arbitrary rational tables on each vertex's typed label histogram. Remove rank-one edge interactions by exact unary absorption (rank zero makes the answer zero). Let `b` be the largest cycle rank of any edge block of the remaining interaction graph, including bridges as blocks of rank zero. With `L` the complete binary input length, the exact weighted sum is computable deterministically in

```
(L+1)^O(1) * 2^O(b / sqrt(log2(b+2)))
```

bit operations and polynomial working space. The constants depend on the fixed alphabet and number of types, not on degrees, coefficient precision, or the number of cyclic blocks.

The proof combines rank-one elimination, block-cut messages indexed by histograms, a linear cyclic kernel, and balanced binary adders with a final logarithmic-arity weight lookup. It invokes the accepted precision-robust Boolean tensor contraction theorem from ProveIt, ultimately based on the OpenAI October 25, 2026 result. It does not reprove that source theorem.

Applications: exact weighted unbounded-width CNF and cardinality CSP; degree-constrained subgraph, orientation, and coloring counts; finite-state neighborhood rules and anonymous graphical-game pure equilibria; profiles and exact sampling. The theorem does **not** assert exact connectedness counting, arbitrary growing alphabets, a matching lower bound, or a general subexponential algorithm for every unrestricted CNF instance.

## Contents

- `paper.tex`, `paper.pdf`: complete proof, applications, dependency and novelty discussion, further research questions.
- `code/verify.py`: standard-library exact rational reference implementation and independent finite checks.
- `verification.json`: recorded successful run, including a dense rank-one graph and a windmill with 30 cyclic blocks sharing a high-degree vertex.
- `provenance/source_manifest.json`: source URLs and exact inspected snapshot identifiers.
- `provenance/audit.md`: proof obligations, scope and limitations.
- `Makefile`: reproduction commands.
- `SHA256SUMS`: integrity manifest.

## Reproduce

Requires Python 3.10+ (standard library only) and a standard pdfLaTeX installation with latexmk, Latin Modern, AMS, geometry, booktabs, microtype, hyperref, enumitem and fancyhdr.

```sh
sha256sum -c SHA256SUMS
python3 code/verify.py
make pdf
```

The executable reference backend enumerates the residual core; it is **not** an implementation or performance benchmark of the upstream subexponential contraction routine. The asymptotic bound is a mathematical consequence of that accepted routine. The tests exercise the structural identities and counting reductions. No Lean formalization, independent peer review, optimality claim, or exhaustive historical priority search is included.

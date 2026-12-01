<a id="anthropic-fine-grained"></a>

# A2. Thin matrix products, 3SUM, APSP, and related algorithms

**Paper:** Josh Alman and Virginia Vassilevska Williams, *Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*, [arXiv:2610.06783v1](https://arxiv.org/abs/2610.06783v1), [full text](https://arxiv.org/html/2610.06783v1).  
**Repository:** [README](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/README.md); [five headline statements](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/EndStatement.lean); [all paper statements](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/PaperStatements.lean); [item-by-item formalization index](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/docs/INDEX.md).

**Conventions.** Unless a result says otherwise, the algorithms are deterministic programs of a word RAM, integer inputs are bounded by $n^\nu$ or $N^\nu$ for each fixed exponent $\nu$, and the words have $O(\log n)$ or $O(\log N)$ bits with a sufficiently large constant. The formal quantifier order is: for each input-magnitude exponent there exist a program, a word-size multiplier, and a uniform running-time constant. $\widetilde O$ suppresses polylogarithmic factors. Matrix products $XY$ below are ordinary products over $\mathbb Z$, unless explicitly called Boolean or $(\min,+)$. Dimensions are positive; the indicated lower bounds on $D$ are part of the statements.

**Problem definitions.** 3SUM asks whether three **distinct input positions** have values summing to zero. Exact Triangle asks whether three edges of a triangle sum to zero; its basic version has three vertex parts of size $n$. For matrices $A,B$, $(A\star B)_{ij}=\min_k(A_{ik}+B_{kj})$ is their $(\min,+)$-product. APSP returns all shortest-path distances in a directed graph with no negative cycle. In $\mathrm{Lop\!-!AE\!-!SparseTri}(n,D)$, two parts $A,B$ have $n$ vertices, a middle part has at most $D$ vertices, and a query set $W\subseteq A\times B$ is given; the task is to decide, for every query pair, whether it has a common middle neighbor. The version prefixed by # returns the number of these neighbors.

- [Statements](statements.md)
- [Lean declarations and proofs](lean.md)

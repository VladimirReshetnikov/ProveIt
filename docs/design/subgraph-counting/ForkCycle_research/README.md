# ForkCycle: Persistent Cyclic-Join Statistics

Research design, December 3, 2026.

A fully persistent exact dynamic four-cycle counter with historical intersection,
turnover and edge co-participation queries. Accepting the catalogued matrix
multiplication upper bound 9/4, the Assadi–Shah parameterized construction
retunes to soft-O(M^(11/17+epsilon)) worst-case updates. A canonical graph-content
trie, forkable microstep state and private trial updates provide exact comparison
of arbitrary retained versions. The second, static query path uses ProveIt's
sparse four-cycle counting theorem. The paper gives the full conditional reduction,
model, space accounting, and four-relation set-join extension.

## Files and reproduction

* `paper.tex`, `paper.pdf`: paper (12 pages), proofs and source citations.
* `forkcycle.py`: exact, runnable Python reference for the persistence and historical-query semantics. It uses a **slower scan-based** backend and Python's exact-key interning; it is not an implementation of the conditional asymptotic bound. The theoretical interner uses a deterministic balanced dictionary. The reference offers the two query paths separately; the paper proves an interleaved race to obtain the minimum bound.
* `verify.py`, `verification.txt`: differential and exhaustive tests and captured output. All tests passed.
* `exponents.py`, `exponents.txt`: exact rational parameter checks and output.
* `sources.md`: inspected source provenance and dependency boundaries.
* `Makefile`, `SHA256SUMS`: reproducibility and integrity.

Requirements: Python 3.10+ (standard library only) and pdfLaTeX with AMS,
Latin Modern, geometry, booktabs, enumitem, microtype and hyperref packages.

```sh
python3 verify.py
python3 exponents.py
make paper.pdf
sha256sum -c SHA256SUMS  # before rebuilding generated files
```

Example:

```python
from forkcycle import ForkCycle
fc = ForkCycle(5)
v = fc.empty
for u,w in [(0,1),(1,2),(2,3),(0,3)]:
    v = fc.set_edge(v,u,w,True)
a = fc.set_edge(v,0,1,False)
b = fc.set_edge(v,1,2,False)
assert fc.count(v) == 1
assert fc.turnover(v,a) == (1,0,0)
assert fc.common(a,b) == 0
```

The claims are conditional on accepted upstream results and the published
parameterized algorithm. This is a research candidate, not a verified priority
claim, a Lean formalization or a practical fast-multiplication benchmark. The
repository is unchanged. No code from Durable7 was copied.

# Sources and novelty check

## ProveIt catalogue

Repository: <https://github.com/VladimirReshetnikov/ProveIt>, commit
`953ad878a88a2692407d0935d6203556f6f15653` (2 December 2026), sparse checkout
of `docs/theorems`.

Read for this note:

- `docs/theorems/README.md`, `docs/theorems/web/README.md`, the vendor and
  category READMEs under `web/`, and both Hexagon catalogues
  (`web/hexagon_catalog.tex`, `web/hexagon_complexity_catalog.tex`).
- The theoretical-computer-science statements of the three vendors, in
  particular
  `web/openai/theoretical-computer-science/137-one-tape-time-simulation-in-two-fifths/137.1-simulating-one-tape-time-in-two-fifths.md`
  and its `lean.md`.
- `RESULTS.md` and the package list, to see which catalogue families the
  existing research packages already use.

### The imported statement

Input W of the paper is Lemma `lem:weighted-evaluation` of entry 137.1,
together with the definitions that precede it there (word graphs; base,
ordinary and history vertices; uniformity; edge weights). The paper restates
these hypotheses in Section 2. Two further lemmas of the same entry,
`lem:homogenization` and `lem:top-coefficient`, are used only in the
orientation appendix.

Statements of entry 137.1 that bear on scope:

- its main theorem is for one writable tape with one head, plus read-only
  input heads; the entry says it is not a bound for multitape machines and
  that a separate section gives an `Õ(√T)` multitape simulation;
- the space bound of the construction is given as `Õ(b + (1 + T/b²)·√b)`,
  which the paging theorem reproduces (Remark 4.9 of the paper);
- the entry's "Limits" paragraph says that changing the three scales of the
  construction does not lower the exponent.

### Overlap with existing packages

- No package under `docs/theorems/packages/` cites family 137 (searched for
  the family number, the directory name and the entry number).
- A search of `docs/theorems` for "random-access machine", "pointer
  machine", "storage modification", "tree evaluation" and "two-thirds-power"
  found only entry 137.1 and unrelated uses.
- The Hexagon complexity catalogue lists a time–space result for
  nondeterministic multitape machines (entry C03). It is not used here and
  does not concern random access.

## Literature

- R. R. Williams, *Simulating Time With Square-Root Space*, STOC 2025,
  arXiv:2502.17779. Theorem 1.5 (multidimensional multitape machines) and
  Remark 1.6 (random-access models left open) are the points of comparison.
- J. Cook, I. Mertz, *Tree Evaluation is in Space O(log n · log log n)*,
  STOC 2024.
- J. Hopcroft, W. Paul, L. Valiant, *On time versus space*, J. ACM 24 (1977).
- J. E. Hopcroft, J. D. Ullman, *Relations between time and tape
  complexities*, J. ACM 15 (1968).
- W. Paul, R. Reischuk, *On time versus space II*, JCSS 22 (1981).
- J. Y. Halpern, M. C. Loui, A. R. Meyer, D. Weise, *On time versus space
  III*, Math. Systems Theory 19 (1986).
- A. Schönhage, *Storage modification machines*, SIAM J. Comput. 9 (1980).
- R. E. Stearns, J. Hartmanis, P. M. Lewis, *Hierarchies of memory limited
  computations*, 1965.

The bibliographic details of the older papers are given from memory of the
standard references and were not re-checked against the publishers' pages.

## Web search, 2 December 2026

Two searches on space-efficient simulation of random-access machines and on
open problems of the square-root-space paper returned Williams's paper and
its Remark 1.6, a 2025 blog note stating that the square-root simulation was
not known for RAMs, and follow-up work on multitape machines. No result
giving a polynomial space saving for random-access machines was found. The
search was short and is not a literature survey.

## Not inspected

The manuscript of family 137 itself (only its catalogued statements), the
Lean development the catalogue links to, and the Hexagon deposits.

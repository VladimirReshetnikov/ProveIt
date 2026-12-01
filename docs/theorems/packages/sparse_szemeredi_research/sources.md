# Source provenance

Repository contents retrieved via the GitHub connector on December 1, 2026. The four requested repositories were surveyed at README/catalogue level, then the selected input was checked in its LaTeX statement and formalization scope. This is not an exhaustive reading of every theorem or proof in all four collections.

## Primary mathematical dependency

- OpenAI, *Quasipolynomial Bounds for Arithmetic Progressions*, September 23, 2026, result family 159. [Paper source, introduction](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex), Git blob `f68b7a6a7c0e0a9a864de51b12aa8d952d05104b`. Exact input: for each fixed k >= 3, there exist C_k,c_k,epsilon_k > 0 such that r_k(N) <= C_k N exp(-c_k (log N)^epsilon_k) for every N >= 2. This statement is assumed, not independently re-proved.
- [Formalization scope](https://github.com/openai/math/blob/main/lean/docs/159.md), Git blob `66ef29e1f3a887a47889812669e9b736c4294b94`: the selected Lean statement proves the reciprocal-sum consequence; the quantitative upper bound is outside that selected statement.
- [OpenAI collection README](https://github.com/openai/math/blob/main/README.md), Git blob `9dc39b832c0b6d9416c18a9c8d396bcda80ce351`.

## Classical tool and related work

- D. Saxton and A. Thomason, *Hypergraph containers*, Inventiones Mathematicae 201 (2015), 925–992. [Repository copy](https://www.repository.cam.ac.uk/handle/1810/246494), Corollary 3.6 including the “Moreover” clause allowing subsets with few edges. Inspected the corollary's rendered PDF page (page 14 of the repository manuscript). The proof of the new transfer uses the exact tuple-of-subsets form and sparse-set extension, not just the number of containers.
- D. Conlon and W. T. Gowers, *Combinatorial theorems in sparse random sets*, Annals of Mathematics 184 (2016), 367–454.
- M. Schacht, *Extremal results for random discrete structures*, Annals of Mathematics 184 (2016), 333–365.
- J. Balogh, R. Morris and W. Samotij, *Independent sets in hypergraphs*, JAMS 28 (2015), 669–709. Theorem 1.1 gives sparse enumeration at fixed relative density.
- P. Morris, M. Ortega and J. Rué, *Counting subsets of integers free of arithmetic configurations*, [arXiv:2607.17746](https://arxiv.org/abs/2607.17746), July 20, 2026. Relevant recent dense enumeration; not used as a proof dependency.

## Other requested collections surveyed

- [Anthropic formal-math README](https://github.com/anthropics/formal-math/blob/main/README.md), Git blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`.
- [AxiomMath erh-totally-real README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md), Git blob `45d32957cf2ea12564176713cbfa745dd514d4a5`.
- [ProveIt docs/theorems README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), Git blob `dbd0f81d97639b493f1cea889e7b68abc62a8baa`. Package titles and stated verification limitations were inspected. The survey does not assert that no related result exists in any package.

No repository write was made. The new arguments have a human-readable proof, but no new machine-checked formal proof. Finite checks are explicitly limited to the combinatorial identities and parameter inequalities they test.

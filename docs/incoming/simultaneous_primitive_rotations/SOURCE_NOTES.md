# Dependencies and novelty notes

## Essential imported result

AxiomMath/erh-totally-real: https://github.com/AxiomMath/erh-totally-real

- README: https://github.com/AxiomMath/erh-totally-real/blob/main/README.md
- Lean main file: https://github.com/AxiomMath/erh-totally-real/blob/main/main.lean
- Statements identified by the repository: `LiteratureERH.totallyReal_poleRemovedZeta`, `LiteratureERH.cm_poleRemovedZeta`.
- We take the claimed half-plane nonvanishing for pole-removed Dedekind zeta functions of totally real and CM fields as established, as requested. We have not built the source Lean project or independently checked its imported literature axioms. The functional equation supplies the complementary half-plane for nontrivial zeros.

## Other supplied repositories

- https://github.com/openai/math : Artin-type results motivated the topic. Not an additional logical premise.
- https://github.com/anthropics/formal-math : surveyed in topic selection; no theorem used in this proof.

## Established literature

- Yen-Mei J. Chen, On Primitive Roots of One-Dimensional Tori, J. Number Theory 93 (2002), 23–33, DOI https://doi.org/10.1006/jnth.2001.2706. The abstract explicitly asserts an individual-point density theorem under GRH for one-dimensional tori over Q.
- Hans Roskam, Artin's primitive root conjecture for quadratic fields, J. Théorie des Nombres de Bordeaux 14 (2002), 287–324, https://www.numdam.org/item/JTNB_2002__14_1_287_0/. Conditional maximal-order density and positivity results.
- Loïc Grenié and Giuseppe Molteni, Explicit versions of the prime ideal theorem for Dedekind zeta functions under GRH, Mathematics of Computation 85 (2016), 889–906, https://doi.org/10.1090/mcom3031. Provides the uniform analytic estimate used in the proof.
- Christopher Hooley, On Artin's conjecture, J. Reine Angew. Math. 225 (1967), 209–220. Source of the classical analytic sieve structure.
- H. L. Montgomery and R. C. Vaughan, The large sieve, Mathematika 20 (1973), 119–134. Brun–Titchmarsh inequality.

The contribution is a deduction from the restricted zero-free theorem: central complex conjugation for norm-one radical towers, simultaneous signed density formulas, absolute convergence and a quantitative Hooley-style tail, and an explicit strictly positive product for a family of arbitrary fixed size. Prior conditional Artin-type results are not claimed as new. Priority of the specific simultaneous formulas has not been established by an exhaustive literature search. The theorem is conditional on the supplied theorem in the sense that we accept it rather than reprove it.

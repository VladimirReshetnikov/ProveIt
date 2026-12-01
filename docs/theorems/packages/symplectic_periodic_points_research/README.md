# The quadratic threshold for rational periodic points

Research archive, December 1, 2026.

## Main results

- A cubic potential gives a globally invertible quadratic exact symplectic map, with quadratic inverse and linear anti-symplectic reverser. When the quadratic configuration zero set is compact, its embedded copy is the entire real nonwandering set; all real periodic points are fixed, and every other full orbit escapes at least doubly exponentially in one time direction.
- Under the specified ProveIt and OpenAI inputs, rational periodic-point existence has Turing degree 0' even with a smooth spherical real nonwandering set and integral fixed points over every p-adic integer ring. Degree one is decidable, so the threshold is exact. Additional-point detection with a known rational fixed point, and least-denominator bounds, are undecidable/noncomputable. For every prescribed exact period m >= 2, a cyclic product also gives undecidability with a connected compact nonwandering manifold, a known rational fixed point, and integral exact-period-m points at every finite prime.
- A complementary complete cubic Hamiltonian flow produces quadratic time-one maps with all iterates quadratic at most, a smooth geometrically integral fixed scheme, and the same rational-periodic-point obstruction.
- An obstruction proves why a nonconstant monotone linear observable precludes everywhere scheme-smooth compact fixed manifolds in symplectic maps.

## Contents and reproduction

- `paper.tex`, `paper.pdf`: full statements, proofs, arithmetic assumptions, source links, limitations, and further research questions.
- `quadratic_dynamics.py`: exact symbolic graph compiler and both dynamical transfers.
- `verify.py`, `verification.txt`, `examples.json`: executed finite exact checks and sample data. The tests include complete symbolic inverse, symplectic Jacobian, and time-reversal identities on small cases; exact escape inequalities; graph lift checks; known-point octic cases; and a cyclic product of exact period three. They are not a proof checker or a general decision procedure.
- `sphere_adapter.py`: optional integration with the existing degree-twelve sphere compiler. The upstream module is not bundled and the adapter was not executed against that module in this environment; the new transfers and octic examples were executed independently.
- `SOURCES.md`: precise repository dependencies and retrieval scope.

```sh
python -m pip install -r requirements.txt
python verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Optional upstream integration: obtain `docs/theorems/packages/algebraic_spheres_degree12/compiler.py` from the repository, then run `python sphere_adapter.py /path/to/compiler.py`. Upstream critical-value elimination can be expensive. The examples in `verify.py` are self-contained and do not require that compiler.

## Scope and limitations

We take the identified source theorems as premises, as requested. The proofs of the transfers are independent of those premises. The primary undecidability result is promise Turing-degree completeness, not a claim of many-one completeness of H10(Q). The optional fixed-dimensional refinement uses the additional integer-definability theorem invoked by the spherical package. No numerical fixed dimension is claimed. The compact transfer's real fixed set is smooth as a manifold, but its algebraic fixed scheme has a nilpotent thickening; the separate Hamiltonian transfer has algebraic smoothness but is generally noncompact. We exclude nonfixed periodic points over R and Q for the compact transfer, not over C or p-adic fields. We do not assert all forward orbits escape forward, historical priority, independent peer review, or Lean verification. The survey examined the package and web/vendor indexes and selected source statements, not every proof of every catalogued result. No repository was modified.

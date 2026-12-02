# Source audit for the selected partial-transpose results

Audit performed on 1 December 2026 (America/Los_Angeles). This is a targeted comparison with the supplied collection and relevant current primary literature. A negative search result supports a candidate extension relative to the inspected sources; it does not establish worldwide historical priority.

## Repository coverage and pinned source

The supplied ProveIt theorem collection was inspected at commit `af989bd6904915ab589471681d9b4582812b452a`. Its README lists 144 research packages and 1042 theorem/proposition/corollary statements. The full `RESULTS.md` was downloaded and searched, the `web` tree was inventoried (1942 tree entries), and relevant statements and full papers were read. This was not a line-by-line reading of every paper in all 144 packages.

Relevant exact source paths:

- `docs/theorems/packages/partial_transpose_rank/paper.tex`: *Sharp partial-transpose rank tradeoffs*, 30 November 2026, prepared for Vladimir Reshetnikov with AI assistance.
- `docs/theorems/packages/simultaneous_crossing_law_2026-11-30/paper.tex`: *Simultaneous Crossing Decompositions over Every Field*.
- `docs/theorems/packages/asymptotic_sum_formula/paper/paper.tex`: *The exact asymptotic sum formula for matrix multiplication*.
- `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md`: the `web` collection's Euclidean-spectrum statement 379.1 was read, along with its linked source lineage.

Pinned partial-transpose source:

https://github.com/VladimirReshetnikov/ProveIt/blob/af989bd6904915ab589471681d9b4582812b452a/docs/theorems/packages/partial_transpose_rank/paper.tex

Pinned highlighted OpenAI source, accepted as an input under the user's instruction:

https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026

The relevant OpenAI labels are `thm:main` in `build/intro.tex` (Euclidean prices), `thm:crossing` in `build/curvature.tex` (integral shifted crossing), and `lem:spectral-closure` in `build/prices.tex` (closure).

## Existing statements that receive explicit credit

The ProveIt partial-transpose paper already contains:

1. `thm:ellipse`: with three equal wire rates, four allowed types, and budgets `(alpha,beta,beta,beta)`, the exact region is `alpha >= 3` or `alpha^2 + 3 beta^2 >= 12`.
2. `cor:missing`: forbidding one of those four types gives exact common exponent `2`, versus unrestricted `sqrt(3)`.
3. `thm:weightedthree`: with wire rates `(u,u,v)` and the ordinary type forbidden, the exact common exponent is `(v+sqrt(v^2+8u^2))/2`.
4. `thm:two`: for two wires of rates `(s,t)`, the exact two-cut budget region is `alpha >= s+t` or `beta >= s+t` or `alpha^2+beta^2 >= 2(s^2+t^2)`.
5. `cor:vector` and `lem:hubs`: the general signed-vector obstruction for arbitrary prescribed cut budgets, and a finite two-hub inequality.
6. Fixed-format algebraic border closure and rank-cancellation results.

The paper explicitly leaves the full four-independent-budget three-wire region and the exact missing-type common exponent for three arbitrary unequal wire rates unresolved.

The simultaneous-crossing package studies the weighted sum of the two flattening ranks of the same pieces, a distinct optimization from allocating separate preferred ranks to different partial-transpose channels. Its weighted law and simultaneous-rank disk are prior results, not new conclusions of the present work.

## Selected result 1: an allocation curve inside the three allowed types

Setting: wire rates `(u,u,v)`, ordinary type forbidden, singleton partial-transpose budgets `(B,B,A)`, where `A` is on the third wire.

Derived exact condition:

`A >= 2u+v` or `(A-v)_+^2+B^2 >= 4u^2+v^2`.

Equivalently, the least `B` equals `sqrt(4u^2+v^2)` for `0 <= A <= v`; equals `sqrt(4u^2+v^2-(A-v)^2)` for `v < A < 2u+v`; and equals zero for `A >= 2u+v`.

Comparison: the prior `thm:weightedthree` identifies the diagonal intersection `A=B`, not this complete constrained allocation curve. The prior one-versus-three ellipse permits the ordinary type and has a different resource model. The new statement refines an already sharp common-budget theorem, using the existing geometric obstruction and crossing/fusion inputs.

No identical allocation formula was found in the inspected collection or targeted current primary literature.

## Selected result 2: two classes of transversal cuts for arbitrarily many wires

Setting: rates `(u,v,t_3,...,t_m)`; group transversal cuts according to whether their first two signs agree. Every cut in one class has budget `a`, every cut in the other has budget `b`. Put `Q=sum_{i>=3} t_i^2`, `S=u^2+v^2+Q`, and `T=sqrt((u+v)^2+Q)`.

Derived exact condition:

`a >= T` or `b >= T` or `a^2+b^2 >= 2S`.

Comparison: `m=2` is exactly the prior two-wire rectangular frontier. The balanced intersection `a=b=sqrt(S)` is the previously known unrestricted fixed-arity optimum. The one-class corner `T` also follows by treating the first two wires as one grouped wire and applying the unrestricted common-budget theorem. The new content is the full asymmetric allocation region between the two cut classes for all fixed `m`, with necessity and a matching construction. For equal rates the forbidden-half penalty `sqrt(m+2)-sqrt(m)` is a useful consequence, but it should not be portrayed as independent of the elementary grouping consequence of the existing unrestricted theorem.

No identical full two-class budget theorem was found in the inspected collection or targeted current primary literature.

## Selected result 3: exact optimization of the three-cut geometric certificate

For three arbitrary positive rates `t_1,t_2,t_3`, and only the three singleton partial-transpose types allowed, the geometric obstruction has exact optimum `rho`, where

`rho^3-(t_1^2+t_2^2+t_3^2)rho-2t_1 t_2 t_3=0`, `rho>0`.

Equivalently, `rho` is the largest eigenvalue of `[[0,t_3,t_2],[t_3,0,t_1],[t_2,t_1,0]]`. A planar Gram matrix attains the optimum, and explicit positive dual weights prove that no higher-dimensional vector placement improves it.

Comparison: the arbitrary-direction obstruction is prior. Its exact optimization for three arbitrary unequal rates was not found in the inspected sources. At `(u,u,v)` the cubic factors and recovers the previously known common exponent. For three distinct rates, this work supplies a sharp geometric certificate and a resulting tensor-rank lower bound. It does not supply a matching tensor decomposition and does not solve the full arbitrary-unequal-rate tensor-rank question.

The complete proof, including a finite quantitative form, is in `sections/05_perron.tex`.

## Current primary literature checked for overlap

### Suvrit Sra

*Euclidean Tensor Prices and Sharp Multiquadratic Composition Bounds*, Hexagon 2611.01066v1, 25 November 2026.

https://hexagonmath.org/pdf/2611.01066v1

Theorem 1.1 proves the unrestricted fixed-arity partial-transpose rank exponent `||t||_2`, over every field and in the algebraic border model. The paper supplies recursive crossing/fusion upper bounds and finite price lower bounds. It does not state the selected constrained-budget curves. Its unrestricted exponent is a necessary baseline attribution.

### Xuyang Peng

*Restricted partition rank of products of diagonal tensors*, Hexagon 2611.01470v1, 30 November 2026.

https://hexagonmath.org/pdf/2611.01470v1

Appendix A, Lemma A.1 proves the general oriented-vector lower bound `alpha >= min_C ||sum_e s_Ce w_e u_e||`. The main paper studies restricted families of partitions and establishes linear and superlinear lower bounds in that setting. It does not evaluate the selected allocated-budget frontiers. The vector-placement method must be credited to this source and the Euclidean price theorem rather than claimed as new.

### Sebastian Pokutta

*Exact-energy crossing decompositions and balanced fusion*, Lemmata v1, 27 November 2026.

https://lemmata.iol.berlin/energy-shell-crossings

Theorem 1 refines finite integral crossings using exact energy levels; Theorem 2 gives balanced finite fusion, with one rank index per cut and a common per-cut bound. These constructions and their finite improvements predate the selected work; the full two-class asymmetric budget region is not stated there.

### Huanyi Zhou

*Asymptotic Spectral Geometry and the Complexity of Tensors*, arXiv:2611.38525v1, 28 November 2026.

https://arxiv.org/html/2611.38525v1

https://arxiv.org/pdf/2611.38525

The 145-page paper was inspected for the relevant geometry, crossing, and budget content. The literal terms “partial transpose” and “partial-transpose” have no matches in the HTML. Its budget statements concern format capacity and tensor resource comparisons; its circuit section uses balanced decompositions. No identical selected partial-transpose allocation theorem was found. This check does not infer absence solely from terminology: the pertinent table of contents, resource-budget statements, and crossing/circuit discussion were also inspected.

### Benjamin Rossman and Davidson Zhu

*Multi-Quadratic Sum-Of-Squares Lower Bounds Imply VNC^1 != VNP*, ITCS 2026, LIPIcs 362, article 113.

https://doi.org/10.4230/LIPIcs.ITCS.2026.113

Section 3 introduces the relevant partial-transpose rank framework. It is background attribution, not a source of the new allocated-budget formulas.

## Attractive directions discarded because they were already known

The exact weighted geometric-median capacity identity, the universal three-tensor lower exponent `2/sqrt(3)`, and its Zariski-open consequences already occur in Josh Alman, Mateusz Michalek, and Virginia Vassilevska Williams, *Upper and lower bounds for the universal asymptotic rank exponent*, Hexagon 2611.01211v1, 26 November 2026 (Lemma 3.5, Theorem 4.1, Corollary 4.2):

https://hexagonmath.org/pdf/2611.01211v1

The odd-order `(m,m,1)` bound `m^2/sqrt(m^2-1/4)` already occurs in Zhou's Theorem 5.22. Related weighted Fermat geometry and upper bounds occur in Yilin Liu, *A uniform exponent bound for asymptotic tensor rank*, Hexagon 2611.00972v1, 24 November 2026:

https://hexagonmath.org/pdf/2611.00972v1

Those statements are excluded from the new-result claims.

## Search scope and assessment

Targeted web searches included combinations of “partial transpose rank”, “asymmetric”, “allocation”, “crossing decomposition”, “budget”, “forbidden”, “three”, and “Perron”, followed by direct primary-source inspection of the papers listed above. The full catalog statement file and relevant full TeX papers were searched for corresponding concepts and formulas.

The two allocation theorems and the Perron optimization appear to be additional deductions relative to the inspected sources. All source theorems are accepted as requested; the new proofs are deductions from the stated accepted inputs and ordinary linear algebra/Euclidean geometry. Neither historical-priority certification nor a claim that the wider community has assessed their significance is justified by this review.

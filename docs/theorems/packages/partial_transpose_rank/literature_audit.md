# Literature and attribution audit

**Audit date:** November 30, 2026 (America/Los_Angeles).  
**Companion manuscript:** `paper.tex`, *Sharp partial-transpose rank tradeoffs*.

## Status of the contribution

The manuscript gives complete deductions from two explicitly accepted results in the specified OpenAI repository: Euclidean spectral prices and integral shifted crossing. The user asked that the repositories' claimed results be assumed correct. This audit records the distinction between those inputs, nearby established results, and the additional conclusions derived in the manuscript. It does not independently certify the repository inputs or historical priority.

The strongest candidate new conclusion is the exact one-versus-three rank-exponent region

\[
I_{n^3}=A_0+A_1^{\Gamma_1}+A_2^{\Gamma_2}+A_3^{\Gamma_3},
\qquad
\operatorname{rank}A_0\le n^{a+o(1)},\quad
\operatorname{rank}A_i\le n^{b+o(1)}\ (1\le i\le3),
\]

\[
\boxed{a\ge3\quad\text{or}\quad a^2+3b^2\ge12.}
\]

Here the latter three bounds are separate bounds with a common exponent budget. They do not assert that each of the three individual ranks must meet the same lower bound. The new content is the matching asymmetric allocation frontier and its restricted-cut consequences. The balanced point, the geometric lower-bound method, and the primitive crossing construction are already established in the sources below.

## Sources and their existing results

### 1. OpenAI: the two accepted inputs

OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, repository manuscript dated 24 November 2026.

- Repository snapshot: [`openai/math`, commit `3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6).
- [Pinned manuscript directory](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026).
- Euclidean prices: Theorem 1.1, source label `thm:main` in [`build/intro.tex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex).
- Integral shifted crossing: Theorem 4.1, source label `thm:crossing` in [`build/curvature.tex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex).
- Sharp common two-wire exponent: Corollary 6.2, source label `cor:crossing-sharp` in [`build/hilbert.tex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/hilbert.tex).
- Spectral closure: source label `lem:spectral-closure` in [`build/prices.tex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex).

For two logarithmic wire rates $s,t>0$, shifted crossing supplies two rank exponents $\sqrt{s^2+t^2+\Delta}$ and $\sqrt{s^2+t^2-\Delta}$, for $-s^2-t^2<\Delta<s^2+t^2$. Its identities and rank factorizations are integral. The common optimum $\sqrt{s^2+t^2}$ is explicitly known. Neither that common optimum nor the availability of asymmetric *upper* constructions is claimed as new here. The additional two-wire result is the complete necessary-and-sufficient budget region, including the rectangular trivial corners.

### 2. Crossing lineage: Anthropic and Khoruzhii

Anthropic, *A $2^{o(n)}$ time algorithm for 3-SAT*, and its associated formalization:

- [Pinned `anthropics/formal-math/eth` snapshot](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336/eth), commit `487d55985d80f85f6b749248c513ec43eae38336`.
- [Paper](https://hexagonmath.org/2610.00577) and [PDF](https://hexagonmath.org/pdf/2610.00577).

The inspected appendices introduce the two-flattening crossing-rank framework and construct crossing pieces. The associated repository includes Lean formalization. This does not mean that the additional theorems in the present manuscript have been formalized.

Kirill Khoruzhii, [*Crossing decomposition for subquadratic noncommutative circuits*](https://lemmata.iol.berlin/crossing-decomposition), Lemmata, 2026, develops the crossing method and its all-field circuit consequences. Integral and signed crossing constructions are established ingredients in this lineage, not discoveries of the present work. The exact shifted form used in the manuscript is attributed to the pinned OpenAI source.

### 3. Sra: the unrestricted balanced optimum is already known

Suvrit Sra, *Euclidean Tensor Prices and Sharp Multiquadratic Composition Bounds*, Hexagon 2611.01066v1, November 2026: [landing page](https://hexagonmath.org/2611.01066v1), [full PDF](https://hexagonmath.org/pdf/2611.01066v1).

The full paper was checked, particularly Theorem 1.1, Theorem 3.2, and Section 4. It establishes the unrestricted fixed-arity partial-transpose rank exponent: for $k$ equal wires of dimension $n$, the optimum is $n^{\sqrt{k}+o(1)}$. For fixed unequal logarithmic sizes $t_i$, the corresponding exponent is $\sqrt{\sum_i t_i^2}$. It also treats finite lower bounds and algebraic border rank.

Consequently the all-four-type three-wire exponent $\sqrt3$, the all-type unequal-wire optimum, and the existence of finite/border lower-bound methods must not be presented as new. The inspected text does not state the one-versus-three ellipse or give the matching construction with one of the four types forbidden.

### 4. Peng: variable-direction lower bounds are already known

Xuyang Peng, *Restricted partition rank of products of diagonal tensors*, Hexagon 2611.01470v1, November 2026: [landing page](https://hexagonmath.org/2611.01470v1), [full PDF](https://hexagonmath.org/pdf/2611.01470v1).

The full ten-page paper, including Appendix A, was checked. **Lemma A.1 already gives the general variable-vector-direction lower-bound mechanism.** The current manuscript explicitly credits this result. Peng also establishes general linear and superlinear restricted-partition-rank lower bounds and discusses the common two-wire exponent.

No statement of the exact three-wire exponent $2$ with one transversal type forbidden, the complete one-versus-three ellipse, or its matching asymmetric fusion construction was found in the inspected text. The candidate extension therefore consists of optimizing and matching a known lower-bound mechanism in this specific allocation problem, not inventing the vector method.

### 5. Pokutta: exact-energy crossing and balanced fusion are already known

Sebastian Pokutta, [*Exact-energy crossing decompositions and balanced fusion*](https://lemmata.iol.berlin/energy-shell-crossings), Lemmata, 27 November 2026.

The inspected entry improves finite common-rank crossing bounds and balanced fusion. These results belong to the established integral-crossing construction framework. No missing-type optimum or complete asymmetric one-versus-three budget region was found in its displayed results. The present manuscript does not claim that fusion, balanced fusion, or finite common-rank improvements are new techniques.

### 6. Partial-transpose-rank context

Benjamin Rossman and Davidson Zhu, *Multi-Quadratic Sum-Of-Squares Lower Bounds Imply $\mathsf{VNC}^{1}\ne\mathsf{VNP}$*, ITCS 2026, LIPIcs 362, Article 113: [DOI](https://doi.org/10.4230/LIPIcs.ITCS.2026.113), [publisher full text](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.113/LIPIcs.ITCS.2026.113.html).

This is existing context for partial-transpose rank and multiquadratic complexity. The definition of the decomposition model and its complexity-theoretic motivation are not new contributions of the manuscript.

### 7. Fan–Hoffman and Lavi: the diagonal-mass bound is classical

Ky Fan and Alan J. Hoffman, *Lower bounds for the rank and location of the eigenvalues of a matrix*, in O. Taussky (ed.), *Contributions to the Solution of Systems of Linear Equations and the Determination of Eigenvalues*, National Bureau of Standards Applied Mathematics Series 39 (1954), pp. 117–130. The relative-diagonal rank inequality is Theorem 1.3.

Yair Lavi, *Vector Packing and Sharp Bounds for Matrices of Bounded Rank*, Hexagon 2611.00449v1, November 2026: [landing page](https://hexagonmath.org/2611.00449v1), [full PDF](https://hexagonmath.org/pdf/2611.00449v1).

The discussion immediately before Lavi's Theorem 5.4 explicitly records the classical consequence

\[
\left(\sum_i\sqrt{|M_{ii}|}\right)^2
\le \operatorname{rank}(M)\sum_{i,j}|M_{ij}|.
\]

The original attribution was checked through Lavi's discussion and bibliography; the original 1954 volume was not independently audited page by page in this task. The manuscript supplies a complete proof and makes no novelty claim for this inequality. Its cancellation section applies this known bound to grouped partial-transpose pieces and derives the specified total-variation and negative-mass inequalities. Those applications and the affine refinement are candidate extensions; a literature-wide priority claim is not justified.

## Contribution map

| Result in the manuscript | Status relative to the reviewed literature |
|---|---|
| Euclidean spectral prices, variable-vector lower bounds, integral shifted crossing, and balanced fusion | Established inputs and methods; credited to the sources above. |
| Unrestricted $k$-wire exponent $\sqrt{k}$, including three-wire $\sqrt3$ | Already established; used for comparison. |
| Full one-versus-three region $a\ge3$ or $a^2+3b^2\ge12$ | Candidate new exact allocation theorem, with lower and upper bounds proved in the manuscript. |
| One forbidden type: optimal common/total rank exponent $2$ | Candidate new sharp restriction result; the all-type comparator is known. |
| Rates $u,u,v>0$, one forbidden type: exponent $(v+\sqrt{v^2+8u^2})/2$ | Candidate new matching restricted family. No formula for three arbitrary unequal rates is claimed. |
| Full two-wire rectangular budget region $\alpha\ge s+t$ or $\beta\ge s+t$ or $\alpha^2+\beta^2\ge2(s^2+t^2)$ | Candidate new complete classification; shifted upper constructions and the balanced optimum are known. |
| Explicit angle-dependent and regular-hexagon finite inequalities | New derivations in this manuscript from known prices; constants are not claimed optimal. |
| Diagonal-mass inequality | Classical Fan–Hoffman consequence; not new. |
| Rank/cancellation/TV applications and affine refinement | Self-contained derivations and candidate applications/refinements of known matrix-rank methods. |

The equal-wire hierarchy by the number of allowed transversal cut types, with exponents $(3,\sqrt5,2,\sqrt3)$, combines known or elementary cases with the candidate new three-type case. It should not be described as four independently new exponents.

## Search coverage and limits

The review combined the pinned repository source, full-text inspection of the Sra and Peng papers, the Khoruzhii and Pokutta entries, the Rossman–Zhu context, and the relevant Lavi discussion. The Anthropic crossing appendices and nearby crossing literature were checked in the companion research. The AxiomMath repository was explored as an alternative direction; none of its results is a dependency of this manuscript.

Targeted queries included combinations of `crossing rank tradeoff tensor`, `partial-transpose asymmetric rank identity`, `crossing decomposition asymmetric`, `partial transpose rank Pareto`, and variants of `trade-off`. The cancellation review additionally used combinations of `nonnegative`, `two flattenings`, `negative mass`, `diagonal`, `entrywise`, and `total variation`. These searches and source comparisons did not reveal a matching complete statement of the principal allocation results.

This is a bounded search, not an exhaustive review of all published, unpublished, differently indexed, or independently circulating work. Sources can be revised after the versions examined. Failure to locate an identical theorem does not prove historical novelty, and the elementary refinements may have prior occurrences under different terminology. The defensible description is **complete new derivations in this manuscript, with candidate novelty relative to the reviewed sources**. Neither worldwide priority nor a community judgment that the result constitutes a breakthrough has been established.

## Scope safeguards

- The principal equalities concern **asymptotic rank exponents**, with quantified arbitrarily small exponent slack and constructions for all sufficiently large integer dimensions. They are not exact finite-dimensional rank formulas.
- The rank results apply over every field using the accepted integral construction. Statements about entrywise signs, absolute values, and total variation are separately restricted to the real or complex settings specified in the manuscript.
- Algebraic border means Zariski closure at fixed dimensions and fixed rank budgets. It does not imply robustness at an arbitrary fixed positive numerical approximation error.
- No complete four-coordinate rank-budget region, no arbitrary-three-unequal-wire restricted formula, and no polynomial-time construction guarantee is asserted.
- The finite computations check identities and examples. They neither verify the accepted asymptotic input theorems nor constitute Lean formalization of the additional results.

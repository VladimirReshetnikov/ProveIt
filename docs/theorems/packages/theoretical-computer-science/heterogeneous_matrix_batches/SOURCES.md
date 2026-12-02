# Source provenance and novelty audit

## Repository inspection

Both the root `docs/theorems` and the `web` subdirectory were inspected using GitHub. The selected result combines the following entries. The catalog also contains results on integer multiplication, counting, SAT and related complexity subjects; those are not assumptions in this note.

1. [ProveIt theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems) and [web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web).
2. [Family 107, exact exponent formalization scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md). For sorted positive weights x >= y >= z, the claimed all-field exponent is x+y+max(0,(x+y)z-xy)^2/(4xyz). [Pinned upstream scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md); [comparator declaration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean).
3. [Exact asymptotic sum formula package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula), December 1, 2026. The manuscript `paper/paper.tex` was read via GitHub; blob SHA `7fab5eef0c437e5b5d4e0fdb051f63b4f440f40c`. Its README identifies Theorems 1.1–1.3 and Corollary 1.4. The paper's exact sum formula (Theorem 1.2 in the package README) is Assumption S in this work. It says that the asymptotic rank of a direct sum is max over a>=0, D(a)<=1, of the sum of (AB)^a1(BC)^a2(CA)^a3, with D(a)=sum(a)-(sum(1/a))^-1 and harmonic term zero on the boundary. Its spectral-hull statement is used only to interpret the price tests as actual spectral points. It already identifies additivity for nondegenerate proportional shapes. We do not claim that result or the exact rectangular exponent as new.
4. [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) and [The matrix multiplication exponent is nine fourths](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), both dated November 24, 2026, related to family 379 in the web catalog. The square exponent result alone does not suffice for this note. We use the stronger exact sum formula from item 3.

## Limited external search, December 2, 2026

Searches for combinations of asymptotic rank, rectangular matrix multiplication, direct sums, logarithmic amortization, asymptotic spectrum, and discretization identified related background:

* Avi Wigderson and Jeroen Zuiddam, [Asymptotic spectra: Theory, applications, and extensions](https://doi.org/10.1090/bull/1880), Bull. Amer. Math. Soc. 63 (2026), 199–331.
* [Asymptotic Rank Speedup Theorems, Revisited](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html), CCC 2026, especially section 4 on Strassen calculus.

No matching quantitative amortization law or sharp universal price-net result was located in this targeted search. This does not prove priority. The new claims are the logarithmic-order worst-case law, integer packing construction, simultaneous approximation theorem and universal-net lower bound. All are conditional deductions rather than an independent verification of the upstream claimed theorem or a new formal proof.

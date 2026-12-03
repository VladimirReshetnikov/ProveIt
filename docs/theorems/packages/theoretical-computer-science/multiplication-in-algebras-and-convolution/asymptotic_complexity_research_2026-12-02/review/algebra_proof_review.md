# Local-algebra paper: proof audit and provenance

## Authoritative deliverables

- `local_algebras.tex` is the complete paper.
- `local_algebras.pdf` is its compiled rendering.
- `local_algebras_reference.py` is the standard-library reference implementation.
- `local_algebras_verification.json` records 27,102 successful finite checks.

The exploratory file `local_algebra_result.md` concerns an earlier noncommutative alternative and is NOT part of the final result. Do not deliver that exploratory file.

## Exact source dependency

Repository: VladimirReshetnikov/ProveIt
Commit: e5cf580f3f474a983f3c1122c8a5af9cac276b42

The square result needs only all-field formal arithmetic matrix multiplication exponent ω=9/4. The rectangular continuum needs the full exact function Ω(x,y,z).

Primary catalog interface:
`docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md`

The interface states that the computational model is division-free programs, counting addition/subtraction/multiplication, with formal identities even over finite fields. It identifies `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent` and links both comparator and implementation. The underlying linked source commit is openai/math 3344da59991ed94f9ba711217b29c1d760badfa6.

The full formula and model are spelled out in:
`docs/theorems/packages/theoretical-computer-science/proveit_complexity_dec02/paper.tex`, Input M.

The existing related algebra result is:
`docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/paper/paper.tex`, Corollary `cor:E`: lower bound in terms of semisimple block degrees and equality for separable algebras. It does not contain the local-algebra/unary-calculus or coordinate-change conclusions developed here.

## What the construction proves without nonclassical input

1. Explicit formula defines a commutative local associative algebra in every characteristic, radical cube zero, residue field F.
2. Its multiplication has the same asymptotic arithmetic exponent as the embedded rectangular matrix multiplication (two products upper, literal specialization lower).
3. In characteristic two each radical element squares to zero, so every one-element polynomial/rational functional calculus equals the first-jet formula and costs O(D+degree).
4. The easy square-zero radical algebra on the same vector space has exactly the same unary functional-calculus maps coordinate by coordinate, despite a different binary product.
5. Inversion has one-product cost outside characteristic two and linear cost in characteristic two; the lower bound outside characteristic two uses a generic-point quadratic extraction.
6. A quadratic triangular chart linearizes the normalized unit group; characteristic two makes it an involution and makes group inversion the identity.
7. Any chart and inverse simultaneously substantially cheaper than multiplication would contradict matrix-multiplication complexity, in the strictly superlinear parameter range.

The nonclassical input converts these unconditional reductions into exact exponents, notably 9/8 in D=3n²+1.

## Audit issues addressed

- Associativity does not rely on commutativity of matrix multiplication. Products of radical elements land in the annihilator W, so both radical triple products vanish.
- In the cross product X'Y the dimensions are p×q times q×r, hence valid even for rectangular inputs.
- Characteristic two is essential for the equality r²=0; the commutative construction uses a PLUS in XY'+X'Y.
- The Θ(D) inversion statement is for formal rational maps with scalar coordinate a varying. On 1+m, inversion is the identity in characteristic two. Over literal F₂-rational points every unit is in that slice, so one should not assert a pointwise finite-set Θ(D) lower bound there.
- Rational-circuit lower bounds cannot be obtained by specializing a=1,Z=0 if intermediate denominators vanish. The paper uses a regular point over the fixed algebraic closure, substitutes X=X₀+tP,Y=Y₀+tQ, and extracts t². Division is then by a nonzero constant at order zero, and is eliminated with O(1) work per gate in the truncated ring.
- The all-field exponent input applies to this fixed algebraic closure; no field that changes with n is needed.
- Chart-plus-inverse lower bounds are only claimed for Ω>L. The additive O(D) composition term does not on its own prove a chart-size Ω(D) lower bound at the input-linear endpoint.
- Every exponent statement allows arbitrary fixed positive slack. The paper does not claim exact Θ(n^{9/4}) gate count without slack.
- This is an arithmetic circuit result, not a bit-operation lower bound, floating-point accuracy guarantee, uniform fast algorithm construction, or cryptographic hardness claim.

## Catalog novelty search

Read the full TCS package index (84 packages), family 379, exact asymptotic sum formula, heterogeneous matrix batches, block tensor networks, and bounded-local-dimension tensor transforms. Searched RESULTS.md and TCS sources for `local algebra`, `radical`, `nilpotent`, `functional calculus`, and `lineariz`. No existing catalog result with the combined statements above was found. Existing nilpotent representation package concerns undecidability, a different task. The algebra construction and triangular chart should not be claimed as new general methods.

## Targeted outside-literature check

Primary source opened:
Markus Bläser, Hendrik Mayer, Devansh Shringi, *On the Multilinear Complexity of Associative Algebras*, STACS 2023, LIPIcs254,12:1–12:18. DOI10.4230/LIPIcs.STACS.2023.12.
https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2023.12

The abstract's dichotomy concerns the number d of multiplied elements in a fixed algebra, polynomial growth when the semisimple quotient is commutative and exponential growth otherwise. Our parameter is growing algebra dimension, with two inputs, so there is no conflict. The source provides historical pointers to Alder–Strassen and radical-sensitive bilinear bounds.

Searches also returned standard literature on commutative bilinear algorithms, algebraic radicals, and unipotent group coordinates. No direct match to the complete sharp separation was located. This limited search does not certify worldwide priority. Newness is stated relative to the inspected catalog; historical construction methods are explicitly acknowledged.

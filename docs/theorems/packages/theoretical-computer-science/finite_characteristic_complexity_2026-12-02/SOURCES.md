# Source and dependency ledger

Repository consulted through the GitHub connector, branch `main`, December 2, 2026. The following blob SHA values were returned by the connector for selected files. They identify the exact file content read, not a repository commit. Upstream repository commits are listed separately.

## Repository survey

- [`docs/theorems/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) — catalog organization and scope (249 packages, 1,862 result statements at the retrieved snapshot).
- [`docs/theorems/RESULTS.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md) — theoretical-CS package headings, selected theorem statements, and targeted searches for overlap.
- [`docs/theorems/web/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) — vendor catalog and upstream pins.
- [`docs/theorems/web/hexagon_complexity_catalog.tex`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex), blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e` — additional survey of complexity results; in particular lower-bound and exact-matching entries. No theorem from this survey is needed as an additional premise.

The entire catalog was not independently verified or read line-by-line. The relevant theorem and package sources below were selected and inspected.

## Imported hardness (the only nonclassical complexity assumptions)

**H (strong):** [OpenAI family 379.3](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.3-circuit-lower-bounds-for-hamiltonian.md), blob `a96dc83692307ec16a3f01b75e42f55440d3d06b`. Theorem `thm:main` in [pinned upstream intro.tex, lines 22–32](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L22-L32). It asserts degree-component border size at least `exp(c*(log m)^2/(log log m)^2)` for HC_m, all sufficiently large m, in every fixed characteristic, uniformly over fields. We use this for ordinary Laurent-series approximating circuits by a coefficient-map/Zariski-closure argument in the proof of Theorem 1.1.

**A (weak):** [Anthropic A4](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md), blob `9fe17b4108f523032e234f928483f233a8d5b1f3`. AF-V02 states the lower bound `m^(c*(log_2 m)^(1/3))` for ordinary approximative HC circuits, in all fixed characteristics. AF-V01 is the corresponding exact bound. The catalog identifies the [upstream repository](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336). Only AF-V02 is needed for the alternative border results.

Both inputs have characteristic-dependent thresholds; neither supplies explicit numerical constants here. No ports hypothesis or ETH assumption is used. Neither lower bound has been independently replayed or verified for this archive.

## Related ProveIt packages

- [`pit-from-permanent-hardness/paper/paper.tex`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/pit-from-permanent-hardness/paper/paper.tex), blob `4ad90d673e438497d5cb800c3927ec47634685a2`. Characteristic-zero general PIT, with polynomial designs and root reconstruction. The new proof replaces the unrestricted root step with a Hasse derivative / separable-root iteration under the individual-degree promise, and substitutes HC for the permanent in small characteristic. The result is not a proof of unrestricted finite-field PIT.
- [`pfaffian_monoid_complexity/paper.tex`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/pfaffian_monoid_complexity/paper.tex), blob `cffae5b21dd3d32e10e44d1c644f5314269f04dd`. Rational skew-matrix networks, commutative monoid side conditions, and NP-hardness for a fixed noncommutative monoid. We adapt its support-preserving switch construction, supply a division-free all-characteristic Pfaffian circuit, and avoid the noncommutative-ring Pfaffian problem by filtering an ordinary scalar polynomial instead.

## External context (not assumptions)

- Dave Goel, [Exact and Modular Counting Dichotomies for Group-Labeled Perfect Matchings, v2](https://hexagonmath.org/2611.01450v2), [expanded v2](https://hexagonmath.org/2611.01449v2), December 1, 2026. The latter advertises deterministic bounded-treewidth decision and matching-equivalence results for normal-Sylow/abelian-quotient groups. The present paper addresses arbitrary graphs, conditionally, in subpolynomial-exponent time rather than polynomial time; it does not establish the counting dichotomies. We checked the online records and search excerpts, not the complete proofs.
- V. Kabanets and R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit lower bounds*, Computational Complexity 13 (2004). Classical hardness-to-randomness context.
- Z. Dvir, A. Shpilka, A. Yehudayoff, [Hardness-Randomness Tradeoffs for Bounded Depth Arithmetic Circuits](https://doi.org/10.1137/080735850), SIAM J. Comput. 39 (2009). Prior use of low individual degree in restricted-depth hardness-to-randomness.
- R. Andrews, [Algebraic Hardness versus Randomness in Low Characteristic](https://eccc.weizmann.ac.il/eccc-reports/2020/TR20-081/), 2020. Related small-characteristic derandomization context.

## Proof dependencies

| Result | Imported input | Proof mechanisms supplied in this manuscript |
|---|---|---|
| Hitting sets, all fixed characteristics | H, or A with weaker rate | Polynomial design, hybrid, Hasse derivative, root iteration, gatewise truncation, finite-field extension and grid enumeration |
| Support filter | None for circuit construction; H/A for deterministic PIT | Boolean Möbius inversion, zero substitutions, coefficientwise multiplication |
| Finite-field Pfaffian networks | None for compilation; H/A for decisions | Switch compilation adapted from previous package; alternating congruence, truncated formal-series inverse, scalar/monoid coordinate circuits |
| Ordered p-group programs | H/A for decisions | Nilpotence of augmentation ideal, bounded Boolean degree even for repeated reads |
| Normal Sylow p-subgroup and abelian quotient | H/A for decisions | Elementary simultaneous triangularization; path expansion; nonzero diagonal scalings and low-degree strict-step filters |
| Growing unitriangular groups | H/A for decisions | Superdiagonal filtration, finite-field equality indicator, explicit parameter optimization |
| Matching, matroid, enumeration corollaries | H/A for decisions | Pfaffian support, minor equivalence, prefix self-reduction |

Status: all newly stated asymptotic algorithmic conclusions are conditional on the specified hardness claim, with complete mathematical arguments in the manuscript. The priority comparison is targeted and the manuscript is not refereed or formally verified.

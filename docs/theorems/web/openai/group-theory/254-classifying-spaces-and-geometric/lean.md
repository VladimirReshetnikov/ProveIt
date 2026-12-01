# OpenAI 254. Classifying spaces and geometric obstructions for Artin groups: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Group theory](../README.md) › [254. Classifying spaces and geometric obstructions for Artin groups](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/254.md).

The Artin $K(\pi,1)$ conjecture asserts that the standard Salvetti complex of every finite-rank Artin group is aspherical. The formalized result proves the equivalent statement that its universal cover is contractible.

It applies to every Coxeter matrix on a finite generating set, including empty and disconnected diagrams and infinite edge labels. The associated Coxeter and Artin groups may be infinite. Later corollaries in the manuscript are not included.

The geometric-action question asks whether every Artin group acts properly and cocompactly by isometries on a proper CAT(0) space. The formalized result gives a counterexample: an Artin group defined by a symmetric matrix on $116$ generators, with diagonal entries $1$ and off-diagonal entries in $\{2,3,\infty\}$.

It admits no such action on any nonempty proper CAT(0) space, in any dimension.

The formalization proves that the intersection of any family of parabolic subgroups of a finite-rank Artin group is parabolic. Every such intersection is already the intersection of at most the rank many members, and every subset has a unique parabolic closure. Both finite and infinite Coxeter labels are allowed.

For irreducible Artin groups with an infinite Coxeter label, it also proves acylindrical hyperbolicity and weak malnormality of every proper parabolic subgroup. These are the intersection and structural consequences selected from the paper.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.HarmonicArtin.salvetti_cover_contractible` | [Contractibility of the Salvetti cover](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HarmonicArtin.lean) | [`OAI.HarmonicArtin.salvetti_cover_contractible`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Topology/ArtinGroups/Realizations/SalvettiCoverContractible.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HarmonicArtin.json) |
| `OAI.ArtinCAT0.main` | [Artin group with no geometric $\mathrm{CAT}(0)$ action](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ArtinCAT0.lean) | [`OAI.ArtinCAT0.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/GroupTheory/ArtinCAT0/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ArtinCAT0.json) |
| `OAI.HarmonicArtin.ParabolicIntersections.unconditional_parabolic_intersections`<br>`OAI.HarmonicArtin.ParabolicIntersections.unconditional_arbitrary_intersections`<br>`OAI.HarmonicArtin.ParabolicIntersections.unconditional_parabolic_closure`<br>`OAI.HarmonicArtin.ParabolicIntersections.unconditional_nonclique_dynamics` | [Parabolic intersections, closures, and structural consequences](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ArtinParabolicIntersections.lean) | [`OAI.HarmonicArtin.ParabolicIntersections.unconditional_parabolic_intersections`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Topology/ArtinGroups/ParabolicIntersections/Main.lean); [`OAI.HarmonicArtin.ParabolicIntersections.unconditional_arbitrary_intersections`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Topology/ArtinGroups/ParabolicIntersections/Main.lean); [`OAI.HarmonicArtin.ParabolicIntersections.unconditional_parabolic_closure`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Topology/ArtinGroups/ParabolicIntersections/Main.lean); [`OAI.HarmonicArtin.ParabolicIntersections.unconditional_nonclique_dynamics`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Topology/ArtinGroups/ParabolicIntersections/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ArtinParabolicIntersections.json) |

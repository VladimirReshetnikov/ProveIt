# OpenAI 237. The three-quarter exponent for honeycomb self-avoiding walk: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Probability and statistical mechanics](../README.md) › [237. The three-quarter exponent for honeycomb self-avoiding walk](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/237.md).

The linked formalization establishes finiteness of the critical bridge measures used in the paper. For every strip height $h\ge1$, the total weight and first length moment of self-avoiding honeycomb bridges from a fixed initial port to a free terminal port are finite. The corresponding sums are also finite when the bridge is confined to the corridor of horizontal width $h(\log h)^2$, including the normalized first-moment sums.

These are supporting summability statements. The paper's $h^{4/3+o(1)}$ mean-length law and its central-visit and hexagonal-chord exponents are outside them.

The linked formalization proves existence of the infinite-length free energy for the critical honeycomb self-avoiding-walk partition function. For every starting vertex, force direction, and real force parameter, the logarithm of the length-$n$ partition function divided by $n$ converges to its stated free-energy limit.

This selected result supplies the limiting free energy. It does not state the paper's small-force exponent, near-critical correlation scale, or the $3/4$ spatial and moment laws.

For critical self-avoiding walks on the honeycomb lattice, the formalization proves that the total weight of paths crossing a strip of height $N$ is comparable to $N^{-1/4}$, while the first horizontal-displacement moment of return paths is comparable to $N^{3/4}$. It also proves finiteness of the strip sums, the exact arch–bridge balance identity, comparison of successive moment increments with bridge mass, and monotonicity of bridge mass. The comparison constants are uniform in the strip height.

For the prescribed-boundary-endpoint companion, let $B_h$ be the total critical weight of strict bridges crossing a strip of integral height $h$, from one fixed bottom port to all compatible top ports, with $B_0=1$. The formalization proves
$c(1+h)^{-1/4}\le B_h\le C(1+h)^{-1/4}$
for all $h\ge0$ and fixed positive constants $c,C$. This includes finiteness of the path sum.

This establishes the bridge-mass estimate in the companion's finite boundary and length inputs, with the terminal port summed over. The companion's main prescribed-endpoint theorem asserts that, for every $\varepsilon>0$, the probability that a chord between two specified ports has length between $R^{4/3-\varepsilon}$ and $R^{4/3+\varepsilon}$ tends to one as $R\to\infty$ in the stated geometries. That length law, its lower bound for the normalizing mass, the arch and strip mean laws, and the remaining moment and renewal conclusions are outside this supporting comparison. The separate strip-mass and displacement-moment results above concern the strip-crossing paper.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.PolynomialVacuumBridge.Corridor.finite_bridge_sums` | [Finiteness of critical bridge mass and first length moments](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HoneycombBridgeFiniteness.lean) | [`OAI.PolynomialVacuumBridge.Corridor.finite_bridge_sums`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/HoneycombCorridor/BridgeFiniteness.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HoneycombBridgeFiniteness.json) |
| `OAI.HoneycombForce.logPartition_tendsto` | [Existence of the honeycomb free-energy limit](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HoneycombFreeEnergy.lean) | [`OAI.HoneycombForce.logPartition_tendsto`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Honeycomb/FreeEnergy.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HoneycombFreeEnergy.json) |
| `OAI.CriticalStrip.critical_strip_mass` | [Critical honeycomb strip mass and displacement moment](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CriticalStripMass.lean) | [`OAI.CriticalStrip.critical_strip_mass`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/StripMass/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CriticalStripMass.json) |
| `OAI.CriticalHoneycomb.finiteBridgeMassEstimate` | [Strict honeycomb bridge mass of order $(1+h)^{-1/4}$](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HoneycombBridgeMassSupport.lean) | [`OAI.CriticalHoneycomb.finiteBridgeMassEstimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/HoneycombChords/BridgeMass.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HoneycombBridgeMassSupport.json) |

# OpenAI 353. Affine Bernstein rigidity through dimension nine and a smooth dimension-ten counterexample: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Differential geometry](../README.md) › [353. Affine Bernstein rigidity through dimension nine and a smooth dimension-ten counterexample](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/353.md).

The formalization proves the Euclidean-complete affine Bernstein theorem for graph dimensions $3\le n\le9$. If a smooth function on a nonempty open convex domain has positive-definite Hessian, satisfies the affine maximal equation, and its graph is complete in the induced Euclidean metric, then the domain is all of $\mathbb R^n$ and the function is a positive-definite quadratic polynomial plus an affine term. Its graph is therefore an elliptic paraboloid.

The paper's extension to immersed hypersurfaces without an initial graph assumption is outside this selected statement.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.AffineBernstein.affine_bernstein` | [Affine Bernstein classification for complete graphs in dimensions three through nine](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/AffineBernstein.lean) | [`OAI.AffineBernstein.affine_bernstein`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/AffineBernstein/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/AffineBernstein.json) |

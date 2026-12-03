# Proof audit

This is a written mathematical audit, not a Lean kernel certificate.

| Obligation | Resolution in paper |
|---|---|
| All-field graph exponent representation | Strassen spectral theorem + wire product, then rational rounding sandwich; imported CAT(0) and clique bound imply the table constraints. |
| Common diameter packing bound | Re-derived from the odd polygon inequality and exterior-row argument. Local slack decomposes exactly as `u delta = s + xi + t eta`. Residual edge slack is nonnegative. |
| Equality in all cycle constraints | Strict length condition makes `t>0`. Therefore zero deficit forces mass and exterior-row slack zero for every diameter pair. |
| Excluding neutral sum at least one | Row equality forces all cycle edges to be diameter pairs; comparing stationary rows at a shared endpoint identifies second neighbors, impossible on an odd cycle. |
| Excluding two or more positive neutral indices | Positive singleton probability forces deterministic alternation off that neutral index. With two positive indices, one would have a distance equal to the diameter, contradicted by stationarity for a replaced anchor pair. |
| Exactly one positive neutral index | If none, row equality gives `(m-1)D`, which falls strictly below the target because `D<=1`. Otherwise single-neutral alternation identifies all other cycle vertices with the anchors, `k` each. |
| Universal three-point metric | Stationarity at aggregated mass `(u,u,1)` solves for the distances `p,q`. Its mass slack is a sum of two squares. |
| Synchronization across disjoint cycles | Stationarity at an outside exceptional point using the first cycle's saturated `(u,u,1)` mass forces distance zero to the first exceptional point. |
| Residual edges | Each is diametral; anchor replacement at the first cycle and Ptolemy force both endpoints to be anchor classes. Every positive vertex is incident to a packed or residual edge. |
| Sufficiency and derivatives | Exact rectangular exponent at `(bu,b,b)` plus a pullback from the three-site spectrum; compact support-function derivative formula. |
| Planar packing equality | Face-boundary parity identifies complements of primal cuts with dual T-joins; T-cut LP dual packs Eulerian primal edge sets of odd size, each containing an odd cycle. |
| Subdivision coloring | Optimal base cut lifts; uncut odd paths use exactly one exceptional internal vertex and contribute one edge to each short class. Padding is disjoint or singly attached at an original vertex. |
| Quantitative rounding | Good triangle implies diameter >= 0.99. Positive singleton probability > 1/(20u), expected loss <= 3 delta. Independent two-color agreement <= 0.00006 puts two vertices within 1/8 of opposite anchors. Approximate stationarity puts the third > 1/4 from both. |
| Hardness threshold | At most Max3Cut(base) triangles can be good; all bad triangles each lose at least 1/(10^6 u). Graph size polynomial with explicit binary padding, exact known cut. Perfect-completeness gap gives constant fraction of the envelope. |

## Executed tests

`verify.py` uses exact `fractions.Fraction` arithmetic. It tests 20,061 assertions, including all nonempty labeled four-vertex simple graphs (63) for the maximum three-block lower bound of padded expansions, 21 subdivision witness instances, and enumeration of finite random-label distributions. It does not enumerate the true spectral set or prove an upper bound for unknown metrics by sampling. In the small-graph tests, the values are **three-block lower bounds**, not the true unknown asymptotic ranks except where the theorem certifies equality.

## Conditions and exclusions

- The field is arbitrary but fixed; the numeric graph-rank results depend on the stated recent source theorems I1–I4. Their validity is assumed for this task.
- Strict packing length is essential to the argument as written. A cycle with `t=0` does not force exterior-row equality from the same deficit identity.
- The padding in the planar and hardness constructions is part of the graph; removing it is not justified. The results concern separated asymptotic tensor rank, not unrestricted circuits, and the hardness input is the graph description, not an explicitly expanded exponentially large tensor array.
- No claim of exact finite-copy rank, new kernel formalization, independent peer review, or established worldwide priority.

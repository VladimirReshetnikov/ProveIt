# Source provenance and dependency map

The supplied GitHub repositories were inspected with the GitHub connector. The following snapshots were used:

- ProveIt: [`b95cab0fbf993a8ae59463d02f8ea50924d8be54`](https://github.com/VladimirReshetnikov/ProveIt/tree/b95cab0fbf993a8ae59463d02f8ea50924d8be54).
- OpenAI math: [`3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6).

## OpenAI source — accepted input EP

Directory: [Euclidean geometry in the asymptotic spectrum of tensors, November 24, 2026](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026).

| File | Git blob SHA | Relevance |
|---|---|---|
| `build/intro.tex` | `badaa033ae1b8c48848922d57a6ac5d4e6aaebac` | Theorem 1.1 (`thm:main`), Euclidean prices over arbitrary fields, compatible with local restrictions and tensor products |
| `build/prices.tex` | `408773173318cb2dc09b5d288d021c969b7fed76` | Price normalization, ordinary sum bound and sublevel closure |
| `build/curvature.tex` | `9269654e26f361ff7b130ae3adcc8007db719a04` | Shifted crossing theorem; background, not separately needed |
| `build/hilbert.tex` | `0eb6c62cecf2c2efd56adab4b84eb10b47a493ee` | Hilbert space invariants and two-wire background |

The two-hub obstruction is reproduced in the note with its finite-size correction and an explicit closure argument. The source theorem is accepted as correct, per the problem premise. We do not assert independent verification of the upstream formal development.

## ProveIt source — accepted input SC and closest prior work

All paths below are relative to `docs/theorems/` in the pinned ProveIt snapshot.

| File | Git blob SHA | Relevance |
|---|---|---|
| `README.md` | `15f7912a39bacc3e040300a0538689e061ea5d2a` | Main theorem collection index |
| `web/README.md` | `985b403abcdc6749a166aefe6a974b19fb85d911` | Web catalog structure |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md` | `f6a58c284d1bd7de5a938ce2659547c8286bfc15` | Web catalog of the highlighted theorem |
| `packages/simultaneous_crossing_law_2026-11-30/sections/03_upper.tex` | `258e965fe21c42d34461c7fae8c4ca1611903ee0` | `thm:finite-fock`, `cor:simultaneous-rank-disk`, proof of individual energy bounds on the same piece |
| `packages/uncrossing_few_cut_types/paper/paper.tex` | `efc229dfa94ad840d8c2d0bb554df92c0c13feea` | Prior Hadamard construction, common bound, four-wire count hierarchy, orthogonal array criterion and explicit open question |
| `packages/uncrossing_few_cut_types/README.md` | `df2cc8c643828bc277f91db38d95a8b015dcd515` | Summary and open problems |
| `packages/uncrossing_few_cut_types/IMPORTED_INPUTS.md` | `bd99b1596ec65fee529fca14edd14ca596662876` | Prior dependency declaration |
| `packages/tensor_rank_allocation_2026-12-01/sections/04_two_classes.tex` | `49d23b757f3eb64c6ee81817a25d2529de4e38ac` | Prior two-class allocation theorem |
| `packages/tensor_rank_allocation_2026-12-01/sections/02_foundations.tex` | `e9280015faf4ff15c907e997f43d89d515707d60` | Prior vector obstruction |
| `packages/tensor_rank_allocation_2026-12-01/sections/06_examples_audit.tex` | `dc259a7b52a87513320f211bf455ecd19ca14b60` | Prior examples and unresolved allocation questions |
| `packages/partial_transpose_rank/README.md` | `a734506e893f5e5af954675b1f2056ec12a8de5d` | Prior partial-transpose rank results |

Key links: [Simultaneous crossing law](https://github.com/VladimirReshetnikov/ProveIt/tree/b95cab0fbf993a8ae59463d02f8ea50924d8be54/docs/theorems/packages/simultaneous_crossing_law_2026-11-30), [Uncrossing wires with few cut types](https://github.com/VladimirReshetnikov/ProveIt/tree/b95cab0fbf993a8ae59463d02f8ea50924d8be54/docs/theorems/packages/uncrossing_few_cut_types), [Web family 379](https://github.com/VladimirReshetnikov/ProveIt/tree/b95cab0fbf993a8ae59463d02f8ea50924d8be54/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its).

The web index and the companion 379.2 entry were also examined for context. The main collection's neighboring tensor packages on simulation, coarsening, universality, dimension hierarchies, conversion gaps, tree activation, cubical geometry and matrix multiplication were screened through their summaries. The review was targeted to relevant tensor results, not a reading of every package or every web family.

## Literature context and precise novelty claim

Related public works: S. Sra, [Euclidean Tensor Prices and Sharp Multiquadratic Composition Bounds](https://hexagonmath.org/2611.01066v1); X. Peng, [Restricted partition rank of products of diagonal tensors](https://hexagonmath.org/2611.01470v1); S. Pokutta, [Energy shell crossings](https://lemmata.iol.berlin/energy-shell-crossings). The targeted literature search did not identify the arbitrary Hadamard subset allocation law or its conditional-budget proof. This is not an exhaustive priority search.

The closest supplied note already proves the unrestricted common exponent, the Sylvester family optimum for a full dyadic Hadamard family, a common lower bound for arbitrary cut families, and the four-wire hierarchy. It uses an orientation selected after simultaneous pieces to keep total energy bounded by a constant. We claim none of these as new. Its explicit open question about the count hierarchy beyond four wires motivates the exact dyadic solution. The allocation paper proves other special asymmetric regions; we neither claim to subsume all of them nor solve the three-unequal-wire forbidden-cut problem.

New deductions in the present manuscript:

1. Conditional descendant means replace the constant energy invariant. This permits any leaf-budget profile above the total-energy threshold, with strictly negative budgets excluding forbidden cuts. The proof is not a preassigned shifted crossing construction.
2. A probability-weighted signed Gram placement proves the universal allocated squared-sum obstruction. A perturbation at the equality boundary yields weighted orthogonality rigidity for positive caps.
3. The upper and lower bounds meet on every subset of every Sylvester family of equal wires and on balanced weighted group families. In particular the cut-count hierarchy is exact for every dyadic wire count, not only four wires or the full family.
4. Grouping and quadratic Walsh profiles give additional quantitative and exact regions, with their hypotheses and remaining gaps stated explicitly.

The proofs rely only on EP and SC in the forms explicitly restated in Section 2. All further deductions use elementary linear algebra, geometry, asymptotic rank bounds and the budget-selection construction. No original source PDFs are redistributed in this archive.

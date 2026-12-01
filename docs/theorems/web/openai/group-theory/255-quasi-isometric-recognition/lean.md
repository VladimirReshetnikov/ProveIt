# OpenAI 255. Quasi-isometric recognition of virtually polycyclic groups: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Group theory](../README.md) › [255. Quasi-isometric recognition of virtually polycyclic groups](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/255.md).

The formalization proves quasi-isometric recognition of virtually polycyclic groups: every finitely generated group quasi-isometric to a finitely generated virtually polycyclic group is itself virtually polycyclic. It also realizes a finite-index subgroup of the recognized group as a uniform lattice in a simply connected solvable Lie group, which may differ from the original ambient group.

The linked structural estimate controls the height-coordinate behavior of self quasi-isometries of the stated unimodular solvable Lie models, up to bounded error and one of finitely many linear height symmetries.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.PolycyclicRecognition.group_recognition`<br>`OAI.PolycyclicRecognition.main_uniform_bounded_height`<br>`OAI.PolycyclicRecognition.lattice_recognition` | [Quasi-isometric recognition of virtually polycyclic groups and solvable lattices](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PolycyclicRecognition.lean) | [`OAI.PolycyclicRecognition.group_recognition`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/GroupTheory/PolycyclicRecognition/Recognition.lean); [`OAI.PolycyclicRecognition.main_uniform_bounded_height`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/GroupTheory/PolycyclicRecognition/Recognition.lean); [`OAI.PolycyclicRecognition.lattice_recognition`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/GroupTheory/PolycyclicRecognition/Recognition.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PolycyclicRecognition.json) |

# OpenAI 275. QMA-hardness of continuum Coulomb energy: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Mathematical physics](../README.md) › [275. QMA-hardness of continuum Coulomb energy](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/275.md).

The formalization proves QMA-hardness of approximating the electronic Coulomb spectral infimum in three-dimensional continuum space when positive integer nuclear charges are encoded in binary. The instances have distinct rational nuclear positions and a unary electron count, and the energy ranges over antisymmetric continuum states and all spin sectors. A deterministic polynomial-time many-one reduction produces the promise gap with threshold separation at least one, while keeping the complete output length polynomial. The same Comparator file also contains the companion unit-charge result.

The formalization proves QMA-hardness of approximating the electronic ground-energy infimum for clamped unit-charge nuclei in the full spinful fermionic continuum. The reduction is deterministic and polynomial time, with rational nuclear positions and separated rational energy thresholds. No orbital basis, magnetic field, additional external potential, or binding premise is part of the input.

The same Comparator file also includes the companion hardness result when positive integer nuclear charges are encoded in binary.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.ContinuumCoulomb.unit_coulomb_qmaHard`<br>`OAI.ContinuumCoulomb.binary_coulomb_qmaHard` | [QMA-hardness of continuum Coulomb energy with binary charges](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ContinuumCoulombHardness.lean); [QMA-hardness of continuum Coulomb ground-energy approximation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ContinuumCoulombHardness.lean) | [`OAI.ContinuumCoulomb.unit_coulomb_qmaHard`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/ContinuumCoulomb/Reduction/Hardness.lean); [`OAI.ContinuumCoulomb.binary_coulomb_qmaHard`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/ContinuumCoulomb/Reduction/Hardness.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ContinuumCoulombHardness.json) |

# Verification record: AugmentationFactor.lean

- Lean: `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`
- Mathlib commit: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Source SHA-256: `d72275452be95ec14710e5a64ba5a59da92968162500f4fbec01f6f2c8a6d83a`
- Compiler exit status: **0**.
- Diagnostics: no errors or warnings in the successful run.
- Axiom output: `AugmentationFactor.check.log`.

Reproduce from a Mathlib checkout at the stated commit, with cached dependencies:

```sh
PATH=/tmp/grh_tooling/lean-4.35.0-linux/bin:$PATH lake env lean /absolute/path/AugmentationFactor.lean
```

Every printed theorem dependency list contains only `propext`,
`Classical.choice`, and `Quot.sound`. The source introduces no custom axioms
and contains no `sorry` proofs.

## Exact scope

The abstract algebraic augmentation-factorization criterion and its finitely supported point-relation interpretation. No geometric family is asserted to satisfy the criterion.

This record does not certify the supplied GRH repository or a shortened GRH proof.

## Successful compiler output

```text
'AugmentationFactor.exists_factor_iff_ker_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'AugmentationFactor.augmentation_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'AugmentationFactor.exists_functional_eq_one_iff_ker_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'AugmentationFactor.exists_functional_eq_one_iff_relations' depends on axioms: [propext, Classical.choice, Quot.sound]
```

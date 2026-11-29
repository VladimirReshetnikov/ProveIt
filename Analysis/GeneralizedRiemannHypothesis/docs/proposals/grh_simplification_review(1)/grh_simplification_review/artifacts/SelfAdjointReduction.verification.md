# Verification record: SelfAdjointReduction.lean

- Lean: `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`
- Mathlib commit: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Source SHA-256: `eebdce0608f523aa7223bdcb4095d9b32277279ba434127d6a8955779a7f4cc1`
- Compiler exit status: **0**.
- Diagnostics: no errors or warnings in the successful run.
- Axiom output: `SelfAdjointReduction.check.log`.

Reproduce from a Mathlib checkout at the stated commit, with cached dependencies:

```sh
PATH=/tmp/grh_tooling/lean-4.35.0-linux/bin:$PATH lake env lean /absolute/path/SelfAdjointReduction.lean
```

Every printed theorem dependency list contains only `propext`,
`Classical.choice`, and `Quot.sound`. The source introduces no custom axioms
and contains no `sorry` proofs.

## Exact scope

The algebraic reduction of a complex linear functional on a star-closed subspace or commutant to its self-adjoint elements. No spectral theorem, determinant/logarithm identity, or full GRH trace identity is verified here.

This record does not certify the supplied GRH repository or a shortened GRH proof.

## Successful compiler output

```text
'SelfAdjointReduction.linearMap_eq_zero_of_selfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfAdjointReduction.linearMap_eq_zero_on_commutant' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfAdjointReduction.matrix_functional_eq_zero_of_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
```

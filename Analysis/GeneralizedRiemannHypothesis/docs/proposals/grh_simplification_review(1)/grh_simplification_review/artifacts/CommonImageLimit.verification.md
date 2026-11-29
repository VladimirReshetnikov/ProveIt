# Verification record: CommonImageLimit.lean

- Lean: `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`
- Mathlib commit: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Source SHA-256: `93071bbfed0acf2f1d04b744d494af3687d9e6ab2824c91273782b4d015e1bcc`
- Compiler exit status: **0**.
- Diagnostics: no errors or warnings in the successful run.
- Axiom output: `CommonImageLimit.check.log`.

Reproduce from a Mathlib checkout at the stated commit, with cached dependencies:

```sh
PATH=/tmp/grh_tooling/lean-4.35.0-linux/bin:$PATH lake env lean /absolute/path/CommonImageLimit.lean
```

Every printed theorem dependency list contains only `propext`,
`Classical.choice`, and `Quot.sound`. No custom axioms or `sorry` proofs are
introduced.

## Exact scope

This verifies the finite-dimensional closed-image argument for one or two
convergent image series, over a complete nontrivially normed field. It neither
assumes nor proves summability of the original family in its algebraic domain.
The two-space corollary preserves one common preimage and permits zero weights.

It does not prove the analytic hypotheses supplying those convergent series,
the theta/Rallis identities, the local dual datum, or the complete GRH proof.

## Successful compiler output

```text
'CommonImageLimit.exists_preimage_of_hasSum_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonImageLimit.exists_preimage_of_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonImageLimit.exists_common_preimage_of_weighted_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

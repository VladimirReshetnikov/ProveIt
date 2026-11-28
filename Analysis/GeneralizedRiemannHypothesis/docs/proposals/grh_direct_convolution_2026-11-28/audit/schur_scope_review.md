# Scope and nonduplication audit: direct scalar-convolution Schur bound

## Snapshot and status

This audit uses ProveIt commit `f05a07be3bda29ddd100931fdb4bb28aeeaaa52b`.
The source corpus contains 803 Lean files and 474,855 physical lines. The target
`Lib/DiscreteSeries/Bessel/SchurBound.lean` has 672 physical lines. These counts
refer to the project's `src` tree, not Mathlib or the human-readable guide.

The proposal is a source-specific mathematical replacement of the proof of
`New.IsBoundedMeasurable.lintegral_sq_convolve_convolve_le`. Its public statement
and sharp constant are preserved. It is not a claim to shorten the entire GRH
argument drastically. The new proof has not been compiled in this audit.

## Mathematical boundary

Retain the convolution algebra, quotient-integral Fubini theorem, translate
orthogonality, and scalar translated-product identity already proved in this
file. Replace the abstract Hilbert-orbit argument with scalar convolution and
one Cauchy–Schwarz cancellation. The new scalar identity
`x * x⋆ = (‖x‖₂² / d) ψ` follows from the retained scalar orthogonality theorem;
the adjoint-Fubini identity then gives the desired scalar convolution bound.
The exact norm identity for `F * h`, with `ψ * h = h`, transfers it to the same
quotient-space statement.

The operative change is therefore the elimination of an intermediate abstract
orbit representation. The old proof builds a span, proves coefficient
integrability by span induction, proves orthogonality by double span induction,
passes an inequality through the topological closure, embeds the quotient
translates into `Lp`, and finally compares two vectors. The replacement works
with the original scalar functions and quotient integrals throughout. It does
not assert holomorphicity of Bessel functions, change the theta-lift estimates,
or substitute a larger general representation theorem.

## Exactly what becomes obsolete

All line numbers below are inclusive, at the pinned commit, in
[`Lib/DiscreteSeries/Bessel/SchurBound.lean`](https://github.com/VladimirReshetnikov/ProveIt/blob/f05a07be3bda29ddd100931fdb4bb28aeeaaa52b/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Lib/DiscreteSeries/Bessel/SchurBound.lean).

| Old material | Lines | Physical lines |
|---|---:|---:|
| `integral_smul_convolve`, `inner_convolve`, and `continuous_of_inner_eq`, including their documentation and two internal blank lines | 312–338 | 27 |
| Entire `Orbit` section, including seven helper declarations | 360–537 | 178 |
| `memLp_two` helper and its local `omit`/documentation | 541–548 | 8 |
| Old proof body of `lintegral_sq_convolve_convolve_le` | 578–621 | 44 |
| **Gross old material replaced or made unnecessary** | **Disjoint intervals above** | **257** |

The four intervals contain 208 nonblank code lines after masking Lean comments
and strings. Eleven helper declarations become unnecessary. The public theorem
statement and documentation occupy lines 562–577 and are not included in the
257-line count. Its documentation can be updated to describe the direct proof.
No global line-saving percentage follows from these numbers. Net savings are
257 minus all newly required helper and proof lines, plus or minus subsequent
documentation choices. Only a compiled patch can settle that number.

The three earlier helper declarations and `memLp_two` are individually small.
Their removal is optional library cleanup; the substantive reduction is the
178-line abstract `Orbit` section together with the old 44-line `Lp` adapter.
If the maintainer prefers to preserve useful general lemmas, those declarations
can remain without changing the new argument. They must then be excluded from
any claimed deletion count.

## Consumers and retained dependencies

The source-wide lexical audit masks nested Lean comments and strings and then
searches every declaration's exact short name. It found **zero uses outside the
target file for all eleven helpers** proposed for removal. No helper carries
an attribute such as `[simp]` that would create an obvious implicit rewrite
dependency. This is good evidence for the proposed boundary, but it is not a
kernel-level constant-dependency query or a successful build.

The public theorem has exactly **one external source occurrence**:
`New/Spanning/Bessel/SchurBound.lean:318`, inside
`IsBesselFunction.hasSchurBound_of_convolve_eq` (statement starts at line 290).
That theorem is consumed by
`New/Spanning/Bessel/FillingData.lean:396` to supply `HasSchurBound` for the
normalized Bessel average. Preserving the public theorem statement is therefore
a concrete way to preserve the downstream interface.

Several nearby results must remain:

- `integral_inner_translate` (262–308) supplies the exact quotient-space Gram
  identity. It has a separate downstream use at
  `New/Spanning/Bessel/SchurBound.lean:252`, in the matrix-coefficient norm theorem
  `lintegral_enorm_sq_integral_inner_translate`; that theorem is used again at
  `FillingData.lean:406`.
- `integral_mul_conj_translate` (343–358) is the scalar orthogonality identity
  needed by the replacement. Its old only consumer was inside `Orbit`, but it
  must not be removed as dead code after changing that section.
- `integral_inv_mul_translate` (125–130) has independent downstream consumers in
  `New/Spanning/Bessel/SchurBound.lean:112` and
  `New/Spanning/Bessel/LargeFunction.lean:649`.
- `convolve_star`, `integrable_convolve`, `continuous_convolve`,
  `convolve_right`, `integrable_smul`, `convolve_assoc`,
  `identDistrib_norm_translate`, `integrable_prod_translate`,
  `integral_inner_convolve`, `lintegral_enorm_sq`, and `apply_one_nonneg`
  support either the retained identities, the proposed proof, or independent
  callers.

No second independent consumer of the *public double-convolution bound* was
found. The proposal should not claim further savings elsewhere without a
separate argument. Its immediate downstream usefulness is already explicit in
the Bessel filling construction.

## Comparison with the proposal corpus

The full proposal audit is in `proposal_audit.md`, with a checksum inventory in
`proposal_corpus_manifest.json`: 22 directories and 373 files, including 349
non-PDF files. The review includes the older ideas recorded in current audits,
not just the names of the current top-level proposals. Focused searches for the
target declaration names, `SchurBound`, Schur convolution/orthogonality,
idempotent convolution, span induction, closed span, and partial isometry found
no earlier proposal for this target or mechanism. This is a nonduplication
assessment of the inspected corpus, not a claim that scalar Schur theory is new.

The closest-looking proposals differ as follows:

| Existing proposal or audited idea | Actual target | Why the present replacement differs |
|---|---|---|
| `grh_simplifications`, integral residual Schur / determinant discrepancy | A finite equivariant Hom module over a DVR in the global Selmer loss | Its Schur argument concerns residual irreducibility and finite module length, not an analytic convolution bound on a unimodular group. |
| `grh_simplifications/audit/proposal_review.txt`, “Bessel restrictions inspected but not promoted” | A rejected Cauchy/Bergman shortcut for the `HasSchurBound`/Sobolev interface | It requires unavailable holomorphicity. The direct scalar-convolution proof uses only the retained idempotent and Fubini contracts and does not address Sobolev estimates. |
| `bessel_dual_completion` | Explicit signed dual completion and local Gram-section derivatives | This changes stationary frame construction, not the proof of the Schur bound. |
| `grh_archimedean_simplification` | Common-kernel projectors and Gaussian negative moments | The projectors act on finite-dimensional frame data and replace separate real-place averaging constructions. They do not replace this Hilbert-orbit convolution argument. |
| `grh-direct-period-groups` | Direct period integrals on the original group and scalar resolvent stationary positions | This avoids auxiliary groups and position constructions, not span induction or the quotient `Lp` adapter in SchurBound. |
| Historical determinant/branching adjoint arguments | Positive Gram/branching operators and determinant estimates | Shared words such as “adjoint” and “orthogonality” do not identify the same source contract. No such package establishes the present scalar energy cancellation as a replacement here. |

The exact prior warning about the unavailable holomorphicity hypothesis appears
in
[`grh_simplifications/audit/proposal_review.txt`, lines 102–104](https://github.com/VladimirReshetnikov/ProveIt/blob/f05a07be3bda29ddd100931fdb4bb28aeeaaa52b/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplifications/audit/proposal_review.txt#L102-L104).
The prior Selmer use of Schur's lemma is described at lines 78–100 of that same
file. Thus those two apparently close hits can be checked directly.

## Reproduction files

Run `python audit_schur_scope.py /path/to/grh/src /path/to/output` to regenerate:

- `schur_source_spans.csv`: exact retained and replaced source intervals, with
  physical, nonblank, and nonblank-code counts;
- `schur_declarations.csv`: declaration boundaries and external-consumer counts;
- `schur_consumers.csv`: each lexical consumer with immutable source URL;
- `schur_scope_summary.json`: total counts, target hash, and one import path from
  `New.Main` to the target file.

The import path establishes that the file is in the dependency closure. The
explicit declaration callers above establish the more relevant fact that the
public bound is used by the Bessel construction. Neither check certifies the
whole GRH development or the proposed Lean replacement.

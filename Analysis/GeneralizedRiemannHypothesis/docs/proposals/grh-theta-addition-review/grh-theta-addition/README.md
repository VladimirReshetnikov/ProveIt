# A shorter theta-function argument for the Dirichlet GRH proof

Open **report.pdf** for the seven-page mathematical review. **report.tex** is its standalone LaTeX source. The first source patch removes the translated degree-two section computation and the half-period phase calculation from the proof of the elliptic doubling laws. The second takes the even part of a complex section to obtain the polynomial its caller needs.

| Candidate patch | Added | Removed | Net saving |
|---|---:|---:|---:|
| cm-addition-laws.patch | 49 | 147 | 98 |
| parity-projection.patch | 15 | 36 | 21 |
| Both | 64 | 183 | 119 |

These are physical lines measured by Git. The patches retire eight intermediate names whose uses in the reviewed source disappear. An external user of those names could retain the reciprocal identity in its original form, take K=1 in the existential coordinate comparison, recover the fourth-root phase on page 3, and prove the old even-section uniqueness result by the Taylor argument on page 4. Keeping optional corollaries changes the line count.

## Source revision and prior work

The review uses [ProveIt 9f4baafe](https://github.com/VladimirReshetnikov/ProveIt/tree/9f4baafefb9e7b63eddc520f55747daf0ed20623/Analysis/GeneralizedRiemannHypothesis), Lean 4.35.0, compiler commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, and mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The guide records its own earlier revision. Permanent anchors and a source import path appear in **evidence/source-index.txt**. The usage evidence in the report identifies the actual downstream statements.

**evidence/proposal-comparison.md** lists all thirteen proposal directories and historical predecessors. The upstream compact edition already derives the coordinate identity by specializing theta addition at a half-period and obtains squared duplication without a phase computation. The present proposal exchanges the two free variables and differentiates the mixed law to supply the unsquared translated formula. The earlier green-socle report already states independence and the count of the elliptic monomials. The proposal on page 5 gives a different ordinary-point proof and applies it to the specific recursive spanning argument. Andrew Sutherland's [independent verification record](https://math.mit.edu/~drew/shortgrh/) concerns the upstream readable and compact editions at 72fead10.

## Included checks

| File under lean/ | Scope |
|---|---|
| AdditionLaw.lean | Two-jet comparison, extension of mixed addition across the lattice, diagonal differentiation, optional recovery of the phase |
| SourceInterfaces.lean | Both analytic patch declarations reproduced verbatim against source-shaped input theorems |
| ParitySourceCheck.lean | The even-polynomial projection from the existing expansion, including support and evaluation |
| GlobalDuplication.lean | Entire homogeneous unsquared duplication and deduction of its quartic square from the cubic |
| Quartic.lean | Two polynomial certificates and the prime-ideal consequence over arbitrary commutative rings |
| QuarticNorm.lean | The two-sided discriminant estimate on all vectors over every ultrametric normed field |
| JetBasis.lean | Independence from distinct leading coefficients, injectivity of the ordinary-point orders, and exact enumeration in positive degree |
| OrdinaryPoint.lean | Independence by factoring out the smallest power of a common vanishing function and evaluating at zero |

The fixtures declare source inputs as hypotheses where indicated. The resulting theorems check the deductions from those inputs. **checks/** contains compiler output and patch audits. The source uses the same theorem inputs in the proposed integration. A full build of the patched project remains outstanding. The basis and norm arguments are companion results with no source patch and no assumed line saving.

## Reproduce the work

From an unmodified checkout at the review commit, set the paths below to the repository and the extracted review directory. Both patch audits work in temporary copies. For the Lean replay, first obtain the project's pinned dependencies. The source checks use Lean with its normal kernel and print axiom dependencies.

```sh
REVIEW=/absolute/path/to/grh-theta-addition
REPO=/absolute/path/to/ProveIt
python3 "$REVIEW/scripts/source_audit.py" "$REPO"
python3 "$REVIEW/scripts/patch_check.py" "$REPO"
python3 "$REVIEW/scripts/audit_addition.py" "$REPO"
cd "$REPO/Analysis/GeneralizedRiemannHypothesis/Lean/grh"
lake exe cache get
lake env bash "$REVIEW/scripts/check_lean.sh"
```

For the PDF, run `latexmk -pdf -halt-on-error report.tex` in the bundle with TeX Live and Latin Modern installed.

## Full project integration

The following commands create a separate, pinned worktree and run the full checks. This is the remaining integration test, distinct from the supplied local proof logs.

```sh
git -C "$REPO" worktree add --detach /tmp/proveit-theta-review 9f4baafefb9e7b63eddc520f55747daf0ed20623
cd /tmp/proveit-theta-review
git apply "$REVIEW/patches/cm-addition-laws.patch" "$REVIEW/patches/parity-projection.patch"
cd Analysis/GeneralizedRiemannHypothesis/Lean/grh
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
lake env leanchecker Main
```

Upstream source excerpts in the patches are accompanied by the repository's license, notice and attribution under **notices/**.

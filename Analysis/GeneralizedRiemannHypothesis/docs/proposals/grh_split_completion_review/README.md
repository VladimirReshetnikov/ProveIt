# A split-completion replacement for the Kisin scalar construction

**Start with `report.pdf`.** Its editable source is `report.tex`.

The proposal makes the existing informal scalar-ring description into the
construction:

\[
C=S[T]/(pT-E),\quad D=C\otimes_S A_{\mathrm{inf}},\quad
R=\widehat C_p[1/p]\hookrightarrow\widehat D_p[1/p]=B^+.
\]

The existing scalar coordinate splits `S → Ainf`. Tensoring, completing and
localizing preserve this identity. The resulting scalar-valued projection
identifies `R` with the current bicommutant, and ordinary functoriality extends
linear maps without the saturated-graph construction.

## Scope of the result

- The report gives a complete mathematical argument for this replacement
  mechanism under the existing chart hypotheses.
- The reusable algebraic core is checked in Lean. The actual `Amax` type
  adapters, continuity lemma for the old endomorphisms, and integrated ProveIt
  patch are **not** implemented.
- Three isolated Lean modules compile and each passes a separate `leanchecker`
  replay. All six recorded commands exit 0. Their displayed axiom inventories
  contain only subsets of `propext`, `Classical.choice`, and `Quot.sound`.
- Affected source is **171 physical / 146 noncomment code lines**, including
  **100 / 85** in the two main implementations to retire. These are gross
  affected lines, not achieved net savings. The proposal does not establish a
  large reduction of the full proof or remove the later arithmetic descent.
- No matching mechanism was found in the 16 proposal dossiers at the main
  review pin, a 17th dossier added during the review, or their preserved
  historical inventories. The source itself already identifies
  the intended ring informally; this proposal changes its formal construction.
- The secondary homogeneous-polynomial observation saves about 12 lines at
  one call site, but its helper is larger. It is not a significant net-saving
  recommendation.

## Exact versions

| Component | Version |
|---|---|
| ProveIt reviewed snapshot | `250b88588f2c0baa9d32559c474f2b5b1b8dec33` |
| Final change check | `5de4aafaf8fc5d50e4050a970dee52284c41c8ba` |
| Lean | `4.35.0` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

The final change check found one added proposal dossier (33 verified text
files) and removals of unrelated unused code. The target Kisin sources are
unchanged. The source census and main manifest remain at the original pin.

The reviewed ProveIt files are under
`Analysis/GeneralizedRiemannHypothesis`. This is a source and component review,
not a new full build or independent certification of the RH/Dirichlet-GRH proof.

## Contents

| Path | Purpose |
|---|---|
| `report.tex`, `report.pdf` | Main analysis, complete replacement proof, source impact, novelty and validation |
| `lean/SplitCompletion.lean` | Checked split base change/completion, scalar projector, centralizer criterion, relative division closure |
| `lean/FilteredFactor.lean` | Checked general coefficient-degree bound for factors |
| `lean/KillingPolynomialsDegreeCut.lean` | Checked isolated source-shaped coefficient extraction contract |
| `lean/lakefile.toml`, `lean/lean-toolchain` | Pinned standalone Lean project |
| `supplement/homogeneous-minpoly-note.tex`, `.pdf` | Full human proof of the stronger homogeneous-minimal-polynomial statement and its limited source benefit |
| `evidence/lean_verification.json` | Compiler/checker output, exit statuses, toolchain and SHA-256 hashes of all three Lean files |
| `evidence/sources.json` | 1,225 reviewed source-file Git blob hashes and explicit PDF omissions |
| `evidence/source_counts.json`, `import_path.json` | Reproducible source counts and textual import path from `Main` to the target |
| `evidence/completion_novelty.md`, `proposal_audit.md` | Candidate-specific exclusion audit and current proposal inventory |
| `evidence/late_proposal_audit.md`, `late_head_check.json` | Final change check and exclusion of the additional proposal |
| `evidence/completion_retirement_counts.json` | Exact source ranges behind the gross affected-line budget |
| `evidence/split_completion_stress_test.md` | Independent mathematical stress test, continuity details and retained obligations |
| `scripts/` | Reproduction and source-verification utilities |

The archive includes no upstream repository, compiled Lean cache, or applied
source patch.

## Build the PDF

With a normal TeX Live installation:

```sh
pdflatex -interaction=nonstopmode -halt-on-error report.tex
pdflatex -interaction=nonstopmode -halt-on-error report.tex
pdflatex -interaction=nonstopmode -halt-on-error report.tex
cd supplement
pdflatex -interaction=nonstopmode -halt-on-error homogeneous-minpoly-note.tex
pdflatex -interaction=nonstopmode -halt-on-error homogeneous-minpoly-note.tex
```

The standard packages listed in the preamble are required. No proprietary fonts
or external figures are used.

## Replay the Lean checks with Lake

From the `lean` directory, using Lean/elan and network access:

```sh
lake update
lake exe cache get Mathlib.LinearAlgebra.TensorProduct.Tower Mathlib.RingTheory.AdicCompletion.Functoriality Mathlib.Algebra.MvPolynomial.NoZeroDivisors Mathlib.Algebra.MvPolynomial.Equiv Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
lake build
lake env lean SplitCompletion.lean
lake env lean FilteredFactor.lean
lake env lean KillingPolynomialsDegreeCut.lean
lake env leanchecker SplitCompletion
lake env leanchecker FilteredFactor
lake env leanchecker KillingPolynomialsDegreeCut
```

`leanchecker` must be available in the selected Lean environment. The files'
`#print axioms` commands produce the inventories. If a particular Mathlib cache
artifact is unavailable, build the indicated import modules from the pinned
source with Lake before building the review modules.

## Replay using an existing compiled Mathlib checkout

```sh
python3 scripts/replay_lean.py \
  --mathlib /path/to/mathlib \
  --lean /path/to/lean \
  --checker /path/to/leanchecker
```

The script verifies the Mathlib commit and Lean version, uses temporary output,
and writes `evidence/lean_verification.json`. An optional `--cache-root` names
a complete alternative root of the already compiled Mathlib artifacts; it was
used during this review for three locally compiled missing Mathlib modules.

## Recheck the source snapshot

Against a ProveIt checkout:

```sh
python3 scripts/verify_sources.py /path/to/ProveIt
python3 scripts/count_sources.py /path/to/ProveIt
```

The default source check covers 1,225 files whose bytes were actually verified:
823 under `Lean/grh`, 49 in the guide, and 353 in the proposals. The three
unavailable new proposal PDFs are listed separately; their TeX and textual
evidence were reviewed. `--include-omitted` checks those PDFs too if present.
These are byte-identity checks, not Lean or mathematical validation.

The size census is 808 Lean source files, 467,929 physical lines, 423,929
nonblank lines, and 294,225 lines after lexical comment masking. Import
membership is weaker than declaration-level dependence; the import evidence
does not claim the latter.

## Attribution

The project credits the proof to Levent Alpöge with Claude. The reviewed source
is the ProveIt development of the readable edition. The guide identifies its
other contributors and distinguishes the conditional zeta reconstruction.
The project and Mathlib provide their own attribution and Apache 2.0 licensing
records. This archive contains new review material and isolated lemmas and
does not redistribute the upstream source tree.

Prepared 28 November 2026 (America/Los_Angeles).

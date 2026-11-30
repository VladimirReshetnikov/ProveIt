# Dirichlet GRH in intuitionistic primitive recursive arithmetic

Translation addendum VI, November 30, 2026. Source revision [d97f9ca4d86369358c8fd71c5f109a245ac1f305](https://github.com/VladimirReshetnikov/ProveIt/tree/d97f9ca4d86369358c8fd71c5f109a245ac1f305/Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation).

Start with **report.pdf**. Section 2 gives the closed first-prime-layer theorem in the repository's iPRA calculus. Sections 3–6 give the disk, representation, crystalline and height arguments and state their input hypotheses. Section 7 traces their uses and records the remaining obligations. The final judgment `Prf PRAAx [] RiemannIPRA.GRH` remains open. The analytic source was inspected at the pinned revision. The kernel replays in this archive concern the arithmetic calculus and its supplements.

## Contents

| Path | What it establishes or contains |
| --- | --- |
| `report.tex`, sibling `.tex` files | Complete editable report. Run `pdflatex report.tex` three times with a standard TeX Live installation to rebuild the PDF and its table of contents. |
| `arithmetic_art/` | Three new proof modules culminating in `GRHPort.PacketRootCount.first_layer_closed`, exact-revision kernel replay, and a higher-prime-power certificate verifier with 28 examples. |
| `higher_art/` | Kernel-checked evaluation of the literal factor sum at a composite modulus and an iPRA rule that carries the required prime guard through the prefix induction. |
| `bit_art/` | Two buffered floor inequalities imply the literal raw endpoint. Three audited proof declarations, with the original endpoint dependencies included. |
| `disks/`, `iteration_art/` | Implementation of bounded disk refinement, original checker/evaluator/descent, and object proofs of the conditional iteration rule. The proof that the specific analytic transition preserves the full state invariant is still required. |
| `analytic_art/` | Exact finite Haar-moment computations for the Flensted–Jensen coefficient, its error estimate in the report, and independent special-case checks. |
| `spectral_art/` | Finite local relation examples, five arithmetic object rules and a Lean-host diagonal congruence theorem. The crystalline comparison in the report is a paper proof under marked hypotheses. |
| `c2_rational/` | General bounded determinant-height checker for a rational Gram matrix, exceptional rational gauges and a homogeneous cone. Two JSON inputs, including a Plücker example, are included. |
| `checks/height_profiles.py` | Exact determinant-height tests with rational, split, and ramified examples. |
| `source_audit/` | Reproducible lexical scan of the 805 analytic solution modules at the pinned Git tree. This inspects source text; the transitive kernel axiom audit requires the separate analytic build. |
| `provenance/` | Git paths and blobs for the source results, a source-pin checker, and a searchable ledger keyed by the IDs in translation addendum V. |

## Reproduce the results

From this directory run the finite examples using Python 3.10 or later with assertions enabled. Only the standard library is required.

```sh
python3 verify.py
```

Use Lean 4.32.0 to include the standalone disk-iteration and binary-floor proofs. The archive supplies their upstream source inputs. Both drivers check the Git blob IDs before compiling in temporary directories.

```sh
python3 verify.py --standalone --lean /path/to/lean-4.32.0/bin/lean
```

For all the above checks, the source-anchor check and the three replays that import the root project, use a checkout at the revision above, the root Lean toolchain, and its locked Lake dependency revisions. Lake needs those dependencies in its cache or access to fetch them. The project replay builds the necessary targets in the specified checkout. Some part-V arithmetic modules have to be compiled in their root-project namespaces. The replay driver performs that adaptation and rebuilds the supplemental files in a temporary directory. The exact-revision transcript is `arithmetic_art/current_replay.txt`.

```sh
python3 verify.py --checkout /path/to/ProveIt \
  --lean /path/to/lean-4.32.0/bin/lean --lake /path/to/lean-4.32.0/bin/lake
```

The remaining transcripts are in each proof or reference directory. The reported Lean axioms concern the host's construction of an object derivation. Its type specifies the object axiom family `PRAAx` and the assumptions, if any. Finite numerical examples exercise the code. General analytic and algebraic assertions use the mathematical proofs in the report.

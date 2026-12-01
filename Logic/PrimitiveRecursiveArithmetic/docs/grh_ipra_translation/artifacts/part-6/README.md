# Replay artifacts, part 6

Proof objects, checks and provenance cited in the report ([`../../report.pdf`](../../report.pdf)) as `artifacts/part-6/...`. They were produced against ProveIt revision [`d97f9ca4d863`](https://github.com/VladimirReshetnikov/ProveIt/tree/d97f9ca4d86369358c8fd71c5f109a245ac1f305); pinned links in the report for this material use the same revision. Paths in this directory are relative to it, so run the replays from here. `../../verify.py --artifacts` runs this bundle together with the others.

The report's text is the merged document in `../../chapters/`; the separate report that originally accompanied these files has been folded into it.

## Contents

| Path | What it establishes or contains |
| --- | --- |
| `arithmetic_art/` | Three new proof modules culminating in `GRHPort.PacketRootCount.first_layer_closed`, exact-revision kernel replay, and a higher-prime-power certificate verifier with 28 examples. |
| `higher_art/` | Kernel-checked evaluation of the literal factor sum at a composite modulus and an iPRA rule that carries the required prime guard through the prefix induction. |
| `bit_art/` | Two buffered floor inequalities imply the literal raw endpoint. Three audited proof declarations, with the original endpoint dependencies included. |
| `disks/`, `iteration_art/` | Implementation of bounded disk refinement, original checker/evaluator/descent, and object proofs of the conditional iteration rule. The proof that the specific analytic transition preserves the full state invariant is still required. |
| `analytic_art/` | Exact finite Haar-moment computations for the Flensted–Jensen coefficient, its error estimate in the report, and independent special-case checks. |
| `spectral_art/` | Finite local relation examples, five arithmetic object rules and a Lean-host diagonal congruence theorem. The crystalline comparison in the report is a paper proof under marked hypotheses. |
| `c2_rational/` | General bounded determinant-height checker for a rational Gram matrix, exceptional rational gauges and a homogeneous cone. Two JSON inputs, including a Plücker example, are included. |
| `checks/height_profiles.py` | Exact determinant-height tests with rational, split, and ramified examples. |
| `source_audit/` | Reproducible lexical scan of the 805 analytic solution modules at the pinned Git tree. This inspects source text; the transitive kernel axiom audit requires the separate analytic build. |
| `provenance/` | Git paths and blobs for the source results, a source-pin checker, and a searchable ledger keyed by the IDs in part 5. |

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

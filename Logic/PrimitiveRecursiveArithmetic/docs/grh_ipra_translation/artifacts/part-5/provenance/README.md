# Source provenance

The tables record immutable inputs from ProveIt at the Git commit in
`revision.json`. Run `python3 provenance/verify_sources.py` from the archive
root to check the included source copies and cross-check the endpoint manifests.
For verification against the Git objects, append the path to a ProveIt checkout
containing that commit. The complete verification output is in `replay.txt`.

* `source_index.tsv` indexes the linked reference files, the guide and
  translation report TeX, the endpoint integration closure, and the upstream
  files vendored under `native/kernel` and `witness/upstream`. When the
  archive contains a copy, its path appears in the included-copies column.
* `analytic_imports.tsv` records every in-project module reached from
  `Lean/grh/src/Main.lean`, with its source blob and its direct internal
  and external imports. Mathlib is locked by the analytic project's own
  Lake manifest. These are module-level dependency edges. The table does
  not measure theorem-level dependencies or constitute an analytic rebuild.
* `source_declarations.tsv` identifies definitions and theorems by name,
  immutable blob, line and permalink, including the source terminal comparison,
  Selmer and twisted determinant bounds, and the Poincaré calculation.
* `endpoint-pin.json` preserves the earlier eight-file target specification,
  including its original revision and formula tree. All eight recorded blobs
  still occur at their original paths at the commit used here.

* `translation_obligations.tsv` maps all 21 obligations in the base report to the new arguments, proof status and remaining closure conditions.

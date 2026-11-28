AUDIT SCOPE

source_manifest.json is generated from immutable Git blobs at commit
5719b1e3620ac993a600a9fcd8ae28e6e6ace986. It records source hashes, selected
replacement regions, and lexical uses of targeted names. It is not a Lean
elaborator dependency graph. The initial analysis pin is also recorded, and
the principal target files were confirmed byte-identical between the pins.

novelty_summary.json and novelty_summary.tsv are the final exclusion inventory:
15 current packages, 41 historical-only packages. Each row distinguishes this
review's own primary-text inspection from inherited secondary inventories.
The historical primary texts were not all independently read. This audit
compares source mechanisms and is not a claim of global literature priority.

proposal_audit.md preserves the initial chronological audit and subsequent
freshness addenda. Its opening section refers to the initial 14-directory
snapshot; the final section and novelty_summary.* give the final 15-current-
package snapshot. The removed direct-convolution package remains excluded.

fresh_sources_manifest.json records the newly inspected proposal artifacts.
Local research paths in provenance fields identify material inspected during
the review, not extra files distributed in this archive. Immutable repository
URLs and Git objects are the durable provenance. The full upstream repository
and proposal corpus are not redistributed here.

replacement_regions.csv contains only disjoint main and secondary regions.
All generic EdgePairEvaluation regions, including the existing supplied-unitary
shortcut, are excluded from the main incremental budget.

REGENERATE
  python3 audit/audit_sources.py /path/to/ProveIt --out audit/source_manifest.json

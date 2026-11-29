Source provenance and count replay
=================================

The reviewed commit is 250b88588f2c0baa9d32559c474f2b5b1b8dec33.
All paths in sources.json are relative to a ProveIt repository root.

The manifest contains exactly 1,225 files whose bytes were checked against
Git blob SHA-1 identities from the pinned GitHub tree:

  Analysis/GeneralizedRiemannHypothesis/Lean/grh       823 verified
  Analysis/GeneralizedRiemannHypothesis/docs/guide      49 verified
  Analysis/GeneralizedRiemannHypothesis/docs/proposals 353 verified

Three new proposal PDFs were absent from the review mirror. Their paths,
expected blob hashes, and sizes are listed separately in omitted_pdfs.
Their TeX sources and other accompanying text were included in verification.
No claim about unlisted files elsewhere in ProveIt is made.

Run these commands from the extracted archive root.
Recheck the 1,225 reviewed paths in a full checkout:

  python3 scripts/verify_sources.py /path/to/ProveIt
  python3 scripts/verify_sources.py /path/to/ProveIt --json

Optionally also check the three PDFs that were absent during the review:

  python3 scripts/verify_sources.py /path/to/ProveIt --include-omitted

Reproduce source_counts.json from the checked source bytes:

  python3 scripts/count_sources.py /path/to/ProveIt --output evidence/source_counts.json

The scripts use only the Python standard library and do not access the
network. A Git blob hash is SHA1(b"blob " + decimal_byte_length + b"\0" +
file_bytes), not the SHA-1 of the unprefixed file. Counts cover the Lean/grh
development only. Nonblank/noncomment lines are a documented lexical measure,
not a count of Lean declarations, proof steps, or dependencies.

verification_run.json records a successful replay on the review mirror:
1,225 expected files, 1,225 matching files, no mismatches or read errors.

import_path.json records a shortest textual import path (12 edges) from
Main to Lib.PadicHodge.Kisin.Bicommutant. It includes the source path, Git
blob hash, and explicit imports for each file along that path. The graph
scan covers all 808 verified src modules and follows local imports only.
This establishes import-closure membership, not a declaration-level
dependency of the final theorems or evidence for deleting other modules.

Successful verification establishes file-content identity. It does not
establish a complete Lean build, absence of extra files, checkout metadata,
or mathematical correctness. No complete upstream source is included here.

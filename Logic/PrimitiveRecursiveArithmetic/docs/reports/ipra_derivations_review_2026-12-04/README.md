# The iPRA Derivations Project — review package

Prepared for Vladimir Reshetnikov, 4 December 2026.

Reviewed repository: https://github.com/VladimirReshetnikov/ProveIt

Exact source revision: **f18492723ad4064be3ec2853533585539d543dbe**

Snapshot commit time: **2026-12-04 09:48:50 America/Los_Angeles (PST)**.
All findings described as current are current at that revision.

## Read the report

Open **report.pdf**. The complete editable source is **report.tex**, with
chapter files under **sections/**, generated tables under **tables/**,
figures under **figures/** and the generated bibliography in **sources.tex**.
The TeX project compiles independently of the ProveIt checkout.

The report assesses the object logic and reflection architecture, the Git
history, foundational frameworks, representative mathematical endpoints,
represented analysis and Gamma, the GRH translation, source corrections,
documentation drift and recommended next steps. Appendices document the
evidence and catalogue all 183 historical research packets.

## Verification boundary

This is a source-and-history review with independently reproduced inventories
and finite checks. It is not a fresh full Lean kernel replay.

- The tracked Derivations source inventory contains 6,782 Lean files,
  1,128,337 physical source lines and 105,054 recognized declaration starts.
  These are lexical source measures, not compiled theorem counts.
- The comment/string-aware scan found no executable admissions or custom
  axiom declarations among the searched forms. Five occurrences of the token
  "admit" were inspected and are local identifiers.
- The GRH report's default verifier ran 21 Python/native scripts successfully.
  No --lean or --artifacts options were used, and the eleven continuation
  bundles were not all separately rebuilt.
- Three small exact witnesses for source corrections already documented by
  the repository were independently reproduced.
- Lean, Lake and Elan were unavailable in the review environment.
  Historical build receipts are attributed to the repository and their
  recorded revisions.
- The final closed iPRA derivation of RiemannIPRA.GRH remains open. Conditional
  receivers and fixed-numeral proofs are not described as that final theorem.

## Package layout

| Path | Contents |
|---|---|
| report.pdf | Compiled report |
| report.tex, sources.tex, sections/ | Complete editable LaTeX |
| tables/ | Area counts, curated milestones and all packet entries |
| figures/ | Source growth and GRH proof-boundary diagrams, PDF and PNG |
| evidence/ | Source inventories, history exports, ledger extracts and replay receipts |
| scripts/ | Inventory, extraction, replay and presentation-generation scripts |
| build.sh | PDF build entry point |
| requirements.txt | Python packages for figure generation and portable timezone data |
| MANIFEST.sha256 | Checksums of the packaged deliverables, excluding the manifest itself |

The archive contains the review and its supporting evidence, not a copy of
the whole source repository or its dependency caches.

## Rebuild the PDF

Install the DejaVu Serif, Sans and Sans Mono fonts and either Tectonic or a
TeX distribution with XeLaTeX and latexmk. From this directory:

~~~sh
bash build.sh
~~~

Equivalent commands are:

~~~sh
tectonic --keep-logs report.tex
~~~

or:

~~~sh
latexmk -xelatex -interaction=nonstopmode -halt-on-error report.tex
~~~

The supplied PDF was compiled using Tectonic 0.17.0. Standard TeX packages used
by the source include fontspec, amsmath, amssymb, mathtools, booktabs, longtable,
tabularx, array, xcolor, graphicx, fancyhdr, enumitem, titlesec, fvextra, xurl and
hyperref. Tectonic may need network access on a first build to populate its
package cache. A PDF rebuilt under another font or TeX installation need not
be byte-identical to the supplied PDF.

## Reproduce the evidence

Use Python 3.12 or newer and Git. Most scripts use only the Python standard
library. Figure generation uses Matplotlib; the history script uses the IANA
America/Los_Angeles timezone database. The optional requirements file supplies
Matplotlib and tzdata for platforms without the timezone database.

Obtain a clean checkout and complete Git commit/tree history:

~~~sh
git clone --filter=blob:none \
  https://github.com/VladimirReshetnikov/ProveIt.git
git -C ProveIt checkout --detach \
  f18492723ad4064be3ec2853533585539d543dbe
~~~

A normal full clone also works. Do not use a shallow clone for history
reproduction. If using sparse checkout, include the Derivations, docs,
ConciseIPRA and Bridge directories and the root project files.

From the report directory, assuming the checkout is at ../ProveIt:

~~~sh
python3 -B scripts/audit_snapshot.py ../ProveIt reproduced
python3 -B scripts/inventory_docs.py ../ProveIt reproduced
python3 -B scripts/capture_history.py ../ProveIt reproduced
python3 -B scripts/extract_ledgers.py ../ProveIt reproduced
python3 -B scripts/check_corrections.py \
  reproduced/correction_checks.json
python3 -B scripts/replay_docs.py ../ProveIt reproduced
~~~

Keep the output directory outside the ProveIt checkout. The source-reading
scripts require the exact reviewed commit and reject tracked modifications,
staged changes and untracked files. Ignored generated files may remain;
the Lean inventory enumerates only tracked files. The history exporter reads
Git objects directly, defaults to the reviewed revision, rejects shallow
history, and can also be used with an explicit --revision.

The replay wrapper copies the report bundle into a temporary directory and
executes the default verify.py there. Its elapsed-time receipt will vary by
machine. It does not execute a Lean build or alter the checkout.

### Which script produces which evidence?

| Producer | Output |
|---|---|
| audit_snapshot.py | source_metrics.json; source_inventory.csv; declaration_inventory.csv; trust_sensitive_tokens.csv |
| inventory_docs.py | docs_packet_inventory.csv; docs_inventory_summary.json |
| capture_history.py | history_summary.json and default/full-history/daily/first-parent CSVs for Derivations, docs and the GRH report's predecessor path |
| extract_ledgers.py | number_theory_claims.json; grh_obligations.json; topic_counts.json; ledger_extraction.json |
| check_corrections.py | correction_checks.json |
| replay_docs.py | grh_doc_replay.log; grh_doc_replay_result.json |
| prepare_report.py | source_references.json; sources.tex; tables/*.tex; figures/*.pdf and *.png |
| Curated review work | history_milestones.csv/.json; review_environment.json; review_findings.json; narrative assessments and selected source-reference list |
| PDF compilation and inspection | report_build.log; report_validation.json |

The GRH JSON contains **11 grouped current-ledger rows**. It is distinct from
the supporting study's separate 21-entry obligations table. Its complete
source-cell text is preserved, including internal mathematical vertical bars.

The selected sixteen milestone assessments are editorial interpretations of
inspected changes; they are not automatically inferred from commit subjects.
The source bibliography's paths are curated, while its URLs and SHA-256 values
are generated and checked against the pinned checkout.

To regenerate presentation artifacts using the evidence already in this
package:

~~~sh
python3 -B scripts/prepare_report.py ../ProveIt
~~~

To substitute newly reproduced evidence, copy the corresponding generated
files into evidence/ first, preserving the curated milestone files.
Do not interpret regenerated counts as a regenerated mathematical review.

## Separate full Lean verification

The repository's root lean-toolchain pins Lean 4.32.0. A suitable independent
build should use that toolchain and the committed dependency manifest,
retrieve the required dependencies, and retain the complete logs of the
explicit targets. Run these commands from the ProveIt repository root:

~~~sh
lake build IPRADerivations
lake build IPRADerivations.Checks.Axioms
~~~

These commands are instructions for a future replay, not a record of commands
executed in this review. The default root build is not evidence that every
optional derivation module was checked. A successful axiom audit establishes
the allowed metatheoretic dependencies of the covered constants; exact
statement scope, inhabited representations and producer obligations remain
separate matters to inspect.

## Integrity

The archive includes per-file SHA-256 checksums:

~~~sh
sha256sum -c MANIFEST.sha256
~~~

All repository-source URLs use the full reviewed commit. Git-history dates
retain both author and committer timestamps, and the report's daily plots and
milestone table use Pacific time. Source size, packet mappings and commit
counts are never combined into a project-wide completion percentage.

THE EXACT COPY COST OF ERASING QUANTUM CORRELATIONS
Research manuscript for Vladimir Reshetnikov, November 28, 2026

READ FIRST
  paper.pdf is the complete paper.
  paper.tex, sections/*.tex and references.bib are its editable sources.

MAIN THEOREM
For n >= 2 fixed finite-dimensional subsystems, each of dimension >= 2,
an arbitrary quantum channel receives m >= 1 independent copies of an
unknown state and returns one n-partite state. It must preserve every
one-site marginal exactly, for every input state.

The optimal worst-case ratio of remaining total correlation is
    max(n-m,0)/(n-1).
The optimum is attained by randomly relabeled block routing. The lower
bound holds against all admissible channels, including collective ones.
Rare shared classical bits witness the bound in fixed qubit dimension.

PURE INPUTS
For the same channel class, restricting the worst-case inputs to pure
states gives coefficient 1 at m=1, and max(n-m,0)/n for m>=2.
Weak GHZ states establish sharpness.

RANDOM RECOMBINATION
The paper also proves the exact coefficient for every partition law and
for t rounds of independent fair donor selection:
    [n - 2^t * (1 - (1-2^(-t))^n)]/(n-1).
It includes weighted donor rules and the exact composition identity.

PROVENANCE AND STATUS
The source idea is the sharp fractional-partition entropy inequality in
ProveIt, Combinatorics/Sidorenko/Research/sharp-incidence-stability/article.tex,
at commit b7d97c7142f09a3501704515d62473386c9e8f84.
The relevant inequality is reproved in the paper. No RH/GRH assumption is
needed. See docs/SOURCE_AUDIT.txt and source_manifest.json for details.

These are complete written proofs from explicitly stated standard quantum
entropy inputs. There is no complete Lean formalization in this archive.
Targeted literature comparisons found no identical minimax formulas;
historical priority is not established. Read the paper's related-work section.

REPRODUCE
  python3 -m pip install -r requirements.txt
  python3 code/verify.py
  python3 code/make_figures.py
  python3 code/build_pdf.py

Or run: make all
The supplied PDF and results can be read without installing anything.
The TeX source uses standard TeX Live packages and BibTeX.

FILES
  paper.pdf                 Complete manuscript
  paper.tex, sections/      Editable LaTeX source
  references.bib            Bibliography
  code/verify.py            Exact finite and numerical diagnostics
  code/make_figures.py      Recreates figures and CSV data
  code/build_pdf.py         Portable TeX build with container fallback
  results/verification.json Actual recorded verification output
  results/*.csv             Data generated from the proved formulas
  results/pdf_qa.json        Final PDF rendering and layout checks
  figures/                  Vector PDF and raster PNG figure
  docs/FORMALIZATION.txt    Precise formalization plan and current boundary
  docs/SOURCE_AUDIT.txt     Repository and literature comparison
  source_manifest.json      Immutable source identifiers
  SHA256SUMS                SHA-256 checksums of archive contents

Checks do not replace proofs: the universal channel lower bound is analytic;
finite enumeration and numerical density matrices cannot establish it.

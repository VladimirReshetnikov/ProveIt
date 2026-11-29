# Counting lattice intersections in the unramified Rallis series

The research report gives a proof of a proposed shortening of the unramified-series argument used by the ProveIt Dirichlet GRH development. Start with **report.pdf**. The companion **report.tex** is self-contained.

## Source revision

- ProveIt commit `666230aaf3f280e9ad5ecb6e81fb88de834e47b3`
- Subproject `Analysis/GeneralizedRiemannHypothesis/Lean/grh`
- Toolchain `leanprover/lean4:v4.35.0`
- Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`

## Verification

Four standalone Lean files prove reusable pieces of the mathematical argument. Their axiom output is recorded in `checks/lean-verification.txt`. The finite local-lattice and adelic integration steps are proved in the report and await formalization in the project.

For a checkout with the pinned Mathlib dependencies built, run from the subproject directory, setting `archive` to the absolute path of this extracted directory.

```sh
for source in "$archive"/lean/*.lean; do
  lake env lean "$source" || exit 1
done
```

Run the finite checks from this extracted directory using Python 3.10 or later. The programs use the standard library.

```sh
python3 checks/check_dyadic_shells.py
python3 checks/check_odd_shell.py
python3 checks/check_split_shell.py
```

The corresponding reference outputs are in `checks/`. The dyadic test includes both mixed-exponent modules and an independent search through all submodules in a finite box. The odd test counts the first nonidentity shell in the rank-two diagonal Hermitian space over the unramified quadratic extension of the 3-adics. The split test weights the indices from a conjugate pair at the boundary rank.

## Reproducing the source comparison

`audit/proposal-comparison.tsv` records the subject of each of the nine active proposals and the three closest historical comparisons. `audit/proposal-sources.json` records the 22 active TeX-file hashes. The keyword output supplements the mathematical comparison.

```sh
python3 audit/audit_source.py /path/to/ProveIt /tmp/rallis-source-audit
python3 audit/audit_proposals.py /path/to/ProveIt > /tmp/rallis-proposals.json
```

The source-range script reads Git objects at the pinned commit. The proposal script reads the working tree, which should be checked out at that commit. The supplied TSV files distinguish physical source ranges, code-bearing lines, lexical references and module imports. They measure the existing implementation. An integrated port would be needed to measure net savings.

## Rebuilding the paper

```sh
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
```

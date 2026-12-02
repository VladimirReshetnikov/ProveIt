# Undecidable factorization lattices of uniform Hurwitz dessins

Research note, 1 December 2026. See `paper.pdf` (11 pages) and `paper.tex`.

The main mathematical construction realizes every finite-group subgroup interval L as the full lower factorization lattice L with one added top, inside a uniform (2,3,7) Belyi map factoring through a fixed genus-14 curve of degree 1092. The full lattice is an ordinal sum with the 942-element subgroup lattice of PSL(2,13), identifying the junction. All intermediate covers are comparable to that fixed quotient. The cover of the genus-14 curve is étale. The transfer has polynomial overhead in the original permutation degree. Using the stipulated OpenAI family 206 input, recognition is undecidable; using its quantitative circuit-template input, the recognition problem and degree/genus envelopes have Turing degree 0'.

## Files and reproduction

- `paper.tex`, `paper.pdf`: proof and compiled manuscript.
- `verify_certificate.py`, `certificate.json`, `verification.log`: deterministic exact verification of the fixed dual-cycle labeling and 2,182 symbolic pair-isolation words (3,276 triangle-relation checks).
- `fixed_lattice.py`, `fixed_subgroup_lattice.json`, `lattice.log`: full subgroup lattice enumeration (942 elements; 3,958 covers; 16 conjugacy classes).
- `construct_cover.py`, `construction.log`: executable monodromy construction and sample regular Klein-four action (310,128 sheets), verified transitive with uniform cycle lengths.
- `transform_lattice.py`, `example_lattice.json`: exact computable padding reduction from a 0/1 finite lattice order table.
- `sources.md`: precise dependency and source notes.
- `build.sh`: regenerate the artifacts and compile the paper.

All Python scripts need Python 3 and its standard library only. LaTeX compilation needs `latexmk`, `pdflatex` and standard LaTeX packages (including Latin Modern).

```sh
python3 verify_certificate.py
python3 fixed_lattice.py
python3 construct_cover.py --self-test
python3 transform_lattice.py example_lattice.json padded.json --covers-only
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

To construct a cover from a finite transitive permutation action, create JSON `{"generators": [[1,0,3,2],[2,3,0,1]]}` (zero-based permutations). Run `python3 construct_cover.py input.json output.json`. The output gives the two monodromy permutations and quotient layer for every sheet. To get the relative lattice padding only, use `--relative` with `transform_lattice.py`; omit `--covers-only` for an explicit full order table.

## Scope

The new transfer is an ordinary proof with a finite computational certificate. The conditional undecidability/halting-degree conclusions assume the recent repository inputs U and T, exactly as requested. No Lean formalization, independent peer review, exhaustive priority search, or explicit algebraic equations over a fixed number field are claimed. The permutation pair specifies each geometric Belyi cover. No repository files were modified.

# A common-shock phase transition for arithmetic covering arrays

Research note, 1 December 2026.

## Main contribution

Let r totally real S4 fields be sampled from the ProveIt squarefree-discriminant family. Require all unramified splitting words on each t-subset, with t=r-s. Set w=1/24, H=log(binomial(r,s)), c_r=w^s H. In the range 1<=s<=r^(1/3), if c_r tends to c in [0,infinity), the proposed fine-scale theorem is

    P(w^t J - H <= x) -> 1-exp(-c) + exp(-c)*exp(-exp(c-x)).

For c>0 the coarse limit of w^t J/H is max(1/3,min(Exp(rate c),1)); for c=0 it is 1. This is a different coverage problem from the full-word and repeated full-word results already in ProveIt.

- `paper.tex`: complete mathematical proof, assumptions, references, and research questions.
- `paper.pdf`: compiled 9-page paper.
- `verify.py`: independent finite exact rational checks for row masses, intersection counts and overlap inequalities, plus numerical evaluation of the limit distributions.
- `verification.txt`: actual output of the script.
- `sources.md`: precise source inventory and status.
- `SHA256SUMS`: checksums of the six preceding files.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 verify.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Verify the delivered checksums before rebuilding, since a new PDF may contain different build metadata. The check output is deterministic and uses only the Python standard library. It is not a Lean proof or evidence for the recent upstream analytic claims. Building requires a standard TeX Live installation (amsmath, amsthm, lmodern, booktabs, microtype, mathtools, hyperref).

## Scope

The new probability theorem is proved under an explicit independent-row model. The arithmetic application imports the catalogued local sampling theorem, reported under squarefree quartics and totally real ERH, rather than independently establishing those breakthroughs. Arithmetic limits are iterated: height first, then number of fields. The c_r -> infinity regime and finer fluctuations at the lower endpoint are open in this paper. The catalog and literature searches were targeted; no claim of world-first priority is made. No repository files were modified.

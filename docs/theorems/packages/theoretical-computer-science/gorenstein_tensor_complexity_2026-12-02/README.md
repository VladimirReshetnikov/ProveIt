# Universal asymptotic tensor complexity in short local Gorenstein algebras

Research package • 2 December 2026

## Contents

- `paper.tex` — self-contained LaTeX research manuscript.
- `paper.pdf` — compiled 11-page manuscript.
- `verify.py` — dependency-free finite verification program (Python 3.8+).
- `verification.txt` — actual output of the verification program.
- `SOURCES.md` — provenance, precise catalogued assumptions, and source locators.
- `SHA256SUMS` — file integrity checks.

## Principal result

Let alpha_F be the universal asymptotic rank exponent of three-tensors over F. The limiting worst-case asymptotic multiplication-rank exponent of standard graded commutative local Gorenstein algebras of Hilbert function (1,h,h,1) is exactly alpha_F. The equality holds even when all structure constants are 0 or 1, and in characteristic two even when every radical element has square zero.

Every n x n x n tensor T admits an explicit completion A(T), of dimension D=12n+2, satisfying

    max(D, r(T)) <= r(mu_A(T)) <= 6 r(T)+54n+3

for both ordinary rank and asymptotic rank. Applying the construction to powers of a fixed tensor gives the matching ordinary division-free arithmetic circuit exponent max(1, log_n asymptotic_rank(T)). A single trilinear scalar retains the full exponent. In characteristic different from two, normalized inversion also retains it. In characteristic two, unary polynomial/rational calculus can instead be identical to that of a linear-cost algebra, with the same Hilbert function, radical flag, socle and Frobenius pairing.

For the shorter class of split local Gorenstein algebras with radical cube zero, the worst asymptotic exponent is exactly 1. The transition at radical fourth power zero is therefore sharp.

The structural theorems are unconditional in terms of the abstract universal exponent. Accepting the recent ProveIt catalogued numerical results gives 2/sqrt(3) <= alpha_F <= 10161/8503, a lower exponent strictly above 9/8. The precise numerical value of alpha_F is not determined here.

## Reproduction

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
sha256sum -c SHA256SUMS
```

The tests checked 636,688 basis triples for associativity, as well as finite-field structural identities and orbit partitions. They do not establish the asymptotic inequalities; those are proved analytically in the paper. No Lean formalization was attempted. No change was made to the GitHub repository.

## Scope

Ordinary circuit statements are for formal polynomial identities over a field with arbitrary fixed field constants and division-free binary arithmetic operations; the full-unit rational formula allows a scalar reciprocal. The exact ordinary exponent is proved for fixed-base power families, not for every changing generic algebra or for a uniform decomposition-finding algorithm. The explicit universal sequence attains the asymptotic-rank exponent. The recent numerical bounds are accepted as premises at the user's request, not independently certified. The construction uses classical symmetric trilinear/Gorenstein ideas and adapts the Kaski–Michałek composition basis; the proposed contribution is the quantitative combination and consequences. External novelty/priority has not been exhaustively established.

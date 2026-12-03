# Sharp canonical equal-GCD Ramsey thresholds

Research note, 2 December 2026.

## Contents

- `paper.tex`: complete mathematical argument, with bibliography and further research questions.
- `paper.pdf`: compiled 10-page paper.
- `verify.py`: standard-library Python finite checks (Python 3.8+).
- `verification.txt`: output from executing the checker.
- `SOURCES.md`: source provenance, comparison to the previous theorem, and scope.
- `SHA256SUMS`: hashes of the preceding files.

## Main results

Let `K(N) = log N / log log N`. Let `F_r(N,d)` be the largest subset of `[N]` admitting `d` colorings such that no r distinct elements have equal pairwise gcds and, simultaneously, a constant or injective color tuple in every coloring.

- For `d=o(K(N))`, `log F_r(N,d)=(log b_r+o(1))K(N)`, where `b_r` is the optimal sunflower growth base. In particular this answers the exact canonical equal-GCD constant question in Section 7 of the earlier ProveIt paper.
- For `d/K(N) -> alpha < infinity`, the exact rate is the mixed sunflower capacity `h_r(alpha)`, defined in terms of finite set-word families. This rate is concave, continuous, and obeys explicit bounds. The result holds with squarefree inputs as well.
- For `d/K(N) -> infinity`, `log F_r(N,d) ~ min(log N, d log w_r)`, where `w_r` is the word (partite) sunflower base. The full-interval coloring budget is asymptotic to `log N/log w_r`.

The only imported nonclassical theorem is the fixed-base sunflower theorem in the web catalog (OpenAI family 379.7, B07). It is assumed correct, as requested. The paper includes a proof of the canonical extension, not a new proof or formal verification of the imported bound. The ordinary exact growth constant (C09) is already in ProveIt and is recovered, not claimed as novel. Numerical values of the capacities remain open here. A targeted literature search did not establish worldwide priority; the improvement over the identified repository theorem is explicit.

## Reproduce

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
sha256sum -c SHA256SUMS
```

The PDF was compiled with pdfTeX and all ten pages were rendered and visually inspected. The finite tests passed; they are not a formal proof of the asymptotic theorem.

# The exact canonical equal-GCD Ramsey exponent

Research note, 2 December 2026.

## Main result
For fixed r >= 3, let b_r be the optimal sunflower growth base. Under the accepted fixed-base sunflower theorem, the canonical equal-GCD extremal function has exactly the same leading logarithmic exponent as the ordinary equal-GCD extremal function:

    log f_can_r(N) = (log b_r + o(1)) log N / log log N.

This answers open problem 1 in the ProveIt sparse canonical Ramsey package, whose two bounds differed by a factor of two in the exponent.

The paper also proves a finite rank bound M_r(k+m), the exact exponent for o(log N / log log N) simultaneous arbitrary colorings, an exact mixed-capacity identity on the critical scale m ~ tau log N / log log N, a sharp explicit formula for palettes of size q < r, and analogues for monic polynomials over finite fields.

## Contents
- `paper.tex`: complete stand-alone LaTeX manuscript, with linked references.
- `paper.pdf`: compiled, eight-page paper.
- `verify.py`: deterministic finite checks (standard-library Python 3).
- `verification.txt`: recorded output of the checks.
- `SHA256SUMS`: checksums of the delivered files.

Rebuild with `pdflatex -halt-on-error paper.tex` twice. Run `python3 verify.py` to reproduce the finite checks. The manuscript was built with pdfLaTeX and its rendered pages inspected.

## Source and scope
- ProveIt `docs/theorems/packages/combinatorics/sparse_canonical_ramsey/sparse_canonical_ramsey.tex` (blob 8faa5c398a2a0b7ace8ce06250f70c7274af1841), explicit open problem 1.
- ProveIt `docs/theorems/packages/theoretical-computer-science/ai_theorem_consequences_2026-12-01/equal_gcd/paper.tex` (blob 2d5f5612b8cc92c2679347cdaf19cf576e8866e1), ordinary equal-GCD exponent and encoding.
- ProveIt `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.7-an-exponential-bound-for-sunflowers.md` (blob dd3226132a3897117a99959861d0229c2a4f79be), reporting OpenAI family 379.7, 24 November 2026. Upstream source commit 3344da59991ed94f9ba711217b29c1d760badfa6.

The fixed-base sunflower theorem is an imported premise accepted per the request, not independently audited. All transfer arguments are proved in the manuscript. No Lean verification was performed. Numerical values of b_r and of the unrestricted mixed capacity at positive slopes are not determined. Worldwide originality is not established by the limited literature search; the exact canonical exponent does settle the explicitly identified open question in the inspected repository source.

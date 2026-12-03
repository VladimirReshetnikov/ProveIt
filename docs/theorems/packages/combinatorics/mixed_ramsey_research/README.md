# Sharp logarithmic exponents for mixed multicolour Ramsey numbers

**Research note, 2 December 2026**

For fixed `s >= 6`, `h >= 1`, the manuscript proves, using the assumed repository results and named external lemmas,

    R(s, 3, ..., 3, t) = t^(s+h-1) / (log t)^(s+h-2+o(1)),

where there are h triangle colours. The lower bound follows by augmenting an ordered projective-flag graph with triangle-free independent-label layers while paying only a constant times t/log t per added layer. The upper bound is known.

## Contents

- `paper.tex` — complete LaTeX research manuscript.
- `paper.pdf` — compiled 11-page manuscript.
- `SOURCES.md` — repository inventory, pinned sources, precise imported lemmas and novelty limitations.
- `proof_audit.md` — checklist of the principal proof obligations, including rounding and conditioning.
- `verify.py` / `verification.txt` — exact finite sanity checks and their recorded output, not an asymptotic or formal proof.
- `Makefile` — build and check instructions.
- `SHA256SUMS` — integrity manifest of delivered files (except itself).

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make paper.pdf
```

A normal TeX Live installation with `lmodern`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `microtype`, `geometry`, `xcolor`, `hyperref`, and `enumitem` suffices. The Python checker uses only the standard library.

The proof is conditional on the repository flag results (assumed correct by request), and uses ACM's structural and open-pair lemmas and classical concentration as imported theorems. The results are candidate research contributions, not independently verified historical breakthroughs. The repository was read only. The selected scope is one fixed clique size at least 6, any fixed number of triangle colours, and a growing final clique size. The argument does not cover s=4 or 5, several fixed clique sizes greater than three, or an unbounded number of colours.

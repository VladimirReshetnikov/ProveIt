# Universal asymptotic tensor orders invisible under every proper grouping

Research note, 1 December 2026.

## Contents

- `tensor_order_universality.tex` — self-contained mathematical exposition and proofs from the cited source assumptions.
- `tensor_order_universality.pdf` — compiled paper.
- `verify.py` — sparse integer polynomial generator, coarsening checks, exact rational spectral evaluations, and subset-order checks.
- `verification.json` — finite verification suite for n=3,4,5 and m=1,2,3.
- `example_n3_m2.json` — detailed polynomial and rational certificate data for the four-tensor example.
- `SOURCES.md` — provenance, source assumptions, and novelty limitations.
- `SHA256SUMS` — archive member checksums (excluding the checksum file itself).

## Reproduce

Requires Python 3.10+ (standard library only) and a standard LaTeX installation with `latexmk` and pdfLaTeX.

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode tensor_order_universality.tex
python3 verify.py --suite > verification.json
python3 verify.py --n 3 --m 2 > example_n3_m2.json
sha256sum -c SHA256SUMS  # before regenerating files, if checking distributed bytes
```

`verify.py --n N --m M` expands the polynomials and checks all 2^M indices and ordered pairs; large parameters are expensive. The sparse polynomial representation is an exact succinct description of the tensors, not a dense tensor materialization. The checks do not prove the universal spectral assumptions or replace the written proof.

The paper assumes the correctness of the source preprint's Euclidean-price and strict spectral-comparison results, as requested. The new arguments were checked mathematically and finite instances tested in exact arithmetic; no formal Lean check or exhaustive historical novelty determination is claimed.

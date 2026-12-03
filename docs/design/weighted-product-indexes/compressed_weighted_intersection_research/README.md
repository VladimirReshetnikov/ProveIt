# Fully persistent compressed weighted-intersection indices (CWII)

Research note, 3 December 2026. This package presents a deterministic, fully persistent, online data structure for exact entries of `X diag(w) Y` with fixed integer X and Y and point changes to w. It is a proposed additional Durable7-style collection, not a modification of either repository.

## Main bounds

For thin dimension D <= N^(1/18), assuming the static integer thin-product theorems AF-F14 and AF-F16 catalogued in ProveIt, the refined variant uses preprocessing O~(N^2/D^0.0672), worst-case updates O~(N^2/D^0.5042), and exact queries O~(D^0.437). Forks are O(1). The compiler works with arbitrary branching histories; its written proof is independent of the imported numerical exponents. The strict improvement is relative to the explicit dense-table checkpoint/buffer tradeoff at matched latency, not a lower bound for all structures. Polylogarithmic factors are suppressed; see the paper for the word-size and history conventions.

## Files

- `paper.tex`, `paper.pdf`: 13-page manuscript, proofs, model, comparison, applications and caveats.
- `reference.py`: functional persistent AVL maps, frozen-job scheduler and exact dense mock backend.
- `verify.py`, `verification.txt`: deterministic exact differential checks, branching and logical-step accounting.
- `certificate.py`, `certificate.txt`: exact-rational interval certificate for the refined parameters of AF-F16.
- `sources.md`: source inventory and scope of literature comparison.
- `Makefile`: convenience targets to rerun tests and compile.
- `MANIFEST.sha256`: checksums of the delivered files (excluding itself).

## Reproduction

With Python 3 (standard library only) and a TeX Live installation containing latexmk, TikZ and the packages named in the manuscript:

```sh
python3 verify.py
python3 certificate.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Or use `make all`. To check the delivered bytes before rebuilding: `sha256sum -c MANIFEST.sha256`.

The reference deliberately uses a dense multiply-add kernel, not the imported asymptotically fast static index. It tests exact semantics and budgeting, not asymptotic or wall-clock performance. The static results are taken as assumptions as requested; neither those results nor the new compiler have been independently machine-formalized here. The novelty audit is targeted, not exhaustive; no claim of historical priority or universal optimality is made.

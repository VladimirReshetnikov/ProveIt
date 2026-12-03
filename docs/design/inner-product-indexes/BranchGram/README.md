# BranchGram

Research note (3 December 2026). See `paper.pdf` and the self-contained LaTeX source `paper.tex` for the model, proofs, complexity tradeoffs, citations, and limitations.

**Reproduce:** run `python3 verify.py` (no third-party dependencies), `python3 exponents.py`, and `make` (requires a standard TeX Live installation). `verification.txt` and `exponents.txt` contain the captured outputs.

The implementation is a semantic reference, not an asymptotically accelerated implementation. It deliberately uses `DenseSlab` in place of the imported AF-F14 thin-product oracle but implements the deterministic augmented AVL Euler sequence in `euler.py`. Its small configurable slab size is for testing boundaries, not for satisfying the imported theorem. The new midpoint cover, persistent point access, signed corrections, pending rows, direct batch sealing, and logarithmic marked-ancestor index are implemented. The tests independently compare nearest marks against parent walks and check AVL invariants. The debug charge set records the proof invariant. No benchmark or Lean verification is claimed.

The mathematical acceleration assumes the stated recent result, as requested. The comparison is with explicit materialization and scan/checkpoint strategies, not a proof of global optimality. The paper's word-RAM theorem uses signed integer values bounded by a fixed polynomial in the vector dimension, and growing histories without garbage collection or confluent merge. No source repository was modified.

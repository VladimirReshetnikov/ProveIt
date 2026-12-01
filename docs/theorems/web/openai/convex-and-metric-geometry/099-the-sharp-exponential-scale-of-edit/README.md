<a id="openai-099"></a>

# OpenAI 099. The sharp exponential scale of edit-distance distortion

**Repository synopsis.** Determines the least distortion of embedding edit distance on words of length at most d into real ℓ1: it is $\exp(\Theta(\sqrt{\log d\,\log\log d}))$. Insertions, deletions and substitutions have unit cost. The constants are uniform over all finite alphabets with at least two symbols, even when the alphabet grows with d; binary words already force the lower bound.

## Manuscripts

- [099.1 — Edit Distance in l1: Matching Bounds up to Constants in the Exponent](099.1-edit-distance-in-l1-matching-bounds-up.md)
- [099.2 — Finite-Circle Obstructions, Binary Codes, and Histogram Embeddings for Edit Distance](099.2-finite-circle-obstructions-binary-codes.md)
- [099.3 — Tree Constructions for the l1 Distortion of Binary Edit Distance](099.3-tree-constructions-for-the-l1.md)

Lean: [`lean.md`](lean.md).

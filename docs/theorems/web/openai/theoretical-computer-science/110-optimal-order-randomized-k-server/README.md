<a id="openai-110"></a>

# OpenAI 110. Optimal-order randomized k-server on arbitrary metrics

**Repository synopsis.** Establishes a randomized competitive ratio $O(\log^2(k+1))$ for k-server on every metric space, matching the worst-case lower-bound order. One policy serves every finite oblivious request sequence, including on infinite unbounded metrics. On finite rational metrics, a uniform implementation has polynomial preprocessing and per-request bit cost in the input length and $\log(t+1)$ at request t, with a finite instance-dependent additive movement constant.

## Manuscripts

- [110.1 — Squared-logarithmic randomized k-server on arbitrary metrics](110.1-squared-logarithmic-randomized-k-server.md)
- [110.2 — Uniform computation of the squared-logarithmic k-server bound](110.2-uniform-computation-of-the-squared.md)

Lean: [`lean.md`](lean.md).

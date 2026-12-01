<a id="lattices-paper-4"></a>

# A5.4. Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE in dimension kn with exponential modulus

**Main statements:** 8. [Paper PDF](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/papers/04-pke-from-gapsvp-classical.pdf) · [Formal statement index](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P04.lean).

**Source overview.**

Let `k, 1/α ≤ n^O(1)`, and consider decision LWE in dimension `kn` with noise rate `α` and
modulus `q ≥ 2^(n/2)/α`.
* Theorem 1.2: GapSVP in rank `n` within `Õ(k n α^(-1/k))` reduces classically to this problem, in time
  `n^O(1) (ln n)^O(k)` times a polynomial in the length of the input.
* Theorem 1.3: so does, within `Õ(k √n α^(-1/k))` and in time `n^O(k)`, the gap problem for the minimum normalized
  determinant `nd_min` of a sublattice.
* Corollary 1.4: Regev's scheme with modulus `2^n` in dimension `kn` is IND-CPA secure against classical
  polynomial-time adversaries unless GapSVP is easy in infinitely many ranks, within `n^(1 + 1/k + o(1))` for fixed `k`,
  or within `n (ln n)^(3/2 + δ)` for suitable `k = Θ(ln n / ln ln n)`.
* Corollary 8.3 and the abstract: decision LWE in a suitable dimension `Θ(n² ln n / ln ln n)`, also with polynomial
  moduli, is at least as hard as GapSVP within `n (ln n)^(3/2 + δ)`.
* Further: `λ₁` against `nd_min` (Section 1.1, on the second reduction) and the smoothing parameter (Corollary 8.4).

- [Statements](statements.md)
- [Lean declarations and formal statements](lean.md)
- [Formal notation reference](../lean-notation.md)

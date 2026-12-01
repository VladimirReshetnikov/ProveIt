<a id="lattices-paper-3"></a>

# A5.3. A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates

**Main statements:** 19. [Paper PDF](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/papers/03-converse-of-the-dual-attack.pdf) · [Formal statement index](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean).

**Source overview.**

* Theorem A. From a circuit that tells Gaussian noise of width `τ` modulo a lattice of rank `n` from uniform points, a
  quantum algorithm finds a nonzero dual vector of norm `Õ(√n)/τ`; conversely, one of norm `O(√(log n))/τ` yields such
  a circuit (`Abstract_converse`).
* `Abstract_Regev`. The IND-CPA security of Regev's cryptosystem rests on search CVP within `Õ(n^(3/2))`.
* Theorem B. SIVP within `Õ(n^(5/4)) α^(-1/2)` reduces quantumly to LWE with dimension `k`, noise rate `α` and modulus
  `q = 2^l ≥ Õ(n^(5/2))/α`, in the ranks `n` up to about `2 k l / log (n^(5/2)/α)`.
* Theorem C. A solution of SIVP for `Λ^⊥(A)` reveals the secret of LWE.
* Theorem 20.1. For small noise rates LWE is equivalent to SIVP within `2^((1 ± ε) ϑ n)` in the ranks of the order of
  `k log q / log (1/α)`, where `2^ϑ` is the root Hermite factor of the basic dual attack.
* Corollary 18.9. SIVP within `O(n √γ)` in rank `n` reduces quantumly to `SVP_γ` in rank `n + 1`.
* `Abstract_exponents`. No polynomial-time black-box reduction to rank `n + O(1)` lowers the exponent `2` or `1/2` of
  `γ` between SVP and SIVP by a constant for all `γ ∈ [poly(n), 2^n]`, unless both are solved within polynomial
  factors in quantum time `n^O(log n)`. Theorem 21.2 and Corollary 21.3: the same for reductions that are linear in the
  number of gates.

- [Statements](statements.md)
- [Lean declarations and formal statements](lean.md)
- [Formal notation reference](../lean-notation.md)

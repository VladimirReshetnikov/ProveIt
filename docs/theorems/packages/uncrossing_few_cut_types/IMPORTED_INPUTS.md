# Imported inputs

The note uses two statements as black boxes. Both are quoted in Section 2 of the paper.

## S — Simultaneous crossing (Theorem 2.1)

> Let `a, b > 0`, `d_n = 2^(an+o(n))`, `e_n = 2^(bn+o(n))`. For every `n` there are `O(n²)` tensors
> `A_{n,j}` and numbers `λ_{n,j} ∈ [-1,1]` with `E(d_n) ⊗ E(e_n) = Σ_j A_{n,j}` and, uniformly in `j`,
> `log₂ rk₊(A_{n,j}) ≤ n √((a²+b²)(1+λ_{n,j})) + o(n)` and
> `log₂ rk₋(A_{n,j}) ≤ n √((a²+b²)(1−λ_{n,j})) + o(n)`, over every field.

Source: ProveIt repository, `docs/theorems/packages/simultaneous_crossing_law_2026-11-30`
(theorem "Finite simultaneous uncrossing", label `thm:finite-fock`, and the entropy estimate in the proof of
the corollary "A simultaneous rank disk", label `cor:simultaneous-rank-disk`), which extends Appendix B of
Anthropic, *A 2^{o(n)} time algorithm for 3-SAT* (Hexagon 2610.00577), to every characteristic.
In the source the pieces are `A_s`, `-S ≤ s ≤ S`, with `r(A_s) ≤ L_H D_p(S+s)` and `c(A_s) ≤ L_H D_p(S-s)`;
the form above is obtained with `λ = s/S`.

Used in: Lemma 3.2 (uniform simultaneous crossing), hence in every construction of the note.
Summing the pieces with `λ ≤ λ₀` and those with `λ > λ₀` gives the two-term shifted crossing theorem of the
OpenAI manuscript (label `thm:crossing`), so that theorem is not needed separately.

## P — Euclidean prices (Theorem 2.2)

> For every field and every real Hilbert space `K` there is a price `H(T; x) ≥ 0` for tensors placed in `K`
> such that (P1) a wire of dimension `d` between `p` and `q` costs `‖p−q‖ log₂ d`; (P2) on every finite set
> of sites of positive diameter the price is a positive multiple of the logarithm of a spectral point
> (monotone under restriction, multiplicative, additive under direct sums, compatible with adding unused
> sites); (P3) sublevel sets at a fixed placement are Zariski closed (over an algebraically closed field).

Source: OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, edition of 24 November 2026,
`openai/math`, commit `3344da59991ed94f9ba711217b29c1d760badfa6`: Theorem 1.1 (label `thm:main`),
Section 2 (calculus of prices; closure lemma `lem:spectral-closure`).

Used in: Theorem 5.1 (vector obstruction), which is the only lower-bound tool of the note.

## Prior results quoted (not needed for the proofs except where stated)

- `υ(E₃) = 2` and `Φ(E₃) = 4` for three equal wires with one cut type missing
  (ProveIt package `partial_transpose_rank`); used for class 12 of Table 1 and reproved in the proof of
  Theorem 1.5 (case `k = 3`).
- The unrestricted exponent `‖t‖₂` (Sra); reproved here as the case of Theorem 1.2 with all types.

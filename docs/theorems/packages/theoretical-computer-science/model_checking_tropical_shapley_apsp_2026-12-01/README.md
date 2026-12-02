# Model checking, max-plus systems, Shapley games and shortest paths below n^(5/2)

Consequences of catalogued algorithmic theorems from three sources.
Delivered 1 December 2026 against ProveIt commit `b95cab0`.

## Contents

| Path | What it is |
| --- | --- |
| `paper.tex`, `paper.pdf` | The paper (12 pages): statements, full proofs, scope notes. |
| `verification/mu_calculus_check.py` | Model-checking game of Definition 2.1 against direct fixed-point semantics. |
| `verification/tropical_check.py` | Theorem 3.2 and Proposition 3.5 against a game-free decision procedure. |
| `verification/shapley_check.py` | Lemma 4.1, Proposition 4.3 and the example of Remark 4.4, in exact rationals. |
| `verification/finegrained_check.py` | Proposition 5.1, Lemmas 5.4 and 5.6, exponent arithmetic of Theorem 5.5. |
| `verification/outputs/*.txt` | Recorded output of each script. |

## Imported inputs (assumed, not proved here)

| Input | Catalogue location | Listed Lean declaration |
| --- | --- | --- |
| A. Turn-based mean-payoff, parity and discounted games solved exactly; strongly polynomial on deterministic arenas with real rewards | `web/openai/theoretical-computer-science/380-…/380.1-…md`, Theorem `thm:games` and the paragraph "Reachability and parity" | none (manuscript only) |
| B. Fixed point of a max-norm contraction to `k` bits in time `poly(n, b, k)` from a rounding oracle | same file, Theorem `thm:contraction` | none (manuscript only) |
| C. Rectangular exponent `ω(a,b,c) = x + y + max(0,(x+y)z−xy)²/(4xyz)`, hence `ω = 9/4`, `α = 1/2` | `web/openai/theoretical-computer-science/379-…/lean.md`, section "Matrix multiplication" | `square_exponent`, `dual_exponent`, `rectangular_exponent` |
| D. `(min,+)`-product of `n×n` polynomially bounded integer matrices in `Õ(n^(3−0.00175/3))`; small-weight directed APSP in `O(n^(2+μ−ε''))` with `ω(1,μ,1) = 1+2μ` | `web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md`, AF-F11, AF-F18, AF-F19 | see the catalogue's `lean.md` |

## Results

| Result | Statement | Inputs |
| --- | --- | --- |
| Theorem 2.4 | Modal μ-calculus model checking in time polynomial in `(|S|+|R|)·|φ|`, independent of alternation depth; the problem is P-complete. | A |
| Corollary 2.5 | Boolean equation systems and emptiness of nondeterministic parity tree automata in polynomial time, independent of the number of priorities. | A |
| Theorem 3.2 | `A⊗x ≤ B⊗x` over `ℝ ∪ {−∞}`: `x_j` can be finite iff the column state `c_j` has value ≥ 0 in the game `Γ(A,B)`; explicit shortest-walk certificate; strongly polynomial for real entries. | A |
| Corollary 3.4 | Max-atom problem; AND/OR precedence constraints with arbitrary time lags. | A |
| Proposition 3.5 | Tropical linear-fractional programming: the feasible levels form a closed half-line with an integer endpoint; polynomial time by bisection. | A |
| Theorem 4.2 | Value of Shapley's concurrent discounted games to `k` bits in time polynomial in the binary input size (including the discount factor) and `k`. | B |
| Proposition 4.3 | ε-optimal stationary strategies from an approximate value, with loss `2ε'/(1−β)`. | B |
| Corollary 4.5 | `(s,a)`-rectangular robust MDPs with polytopes in inequality form, solved exactly. | B |
| Proposition 5.1 | `ω(1,μ,1) = 1+2μ−t` has the unique solution `μ(t) = (t+√(1+t²))/2` for `0 ≤ t ≤ 3/4`. | C |
| Theorem 5.2 | Directed APSP with polylogarithmic integer weights in `O(n^(5/2−ε))`. | C, D |
| Theorem 5.5 | `(min,+)`-convolution of polynomially bounded integer sequences in `Õ(n^(2−0.00175/6)) ≤ O(n^1.99971)`. | D |
| Corollary 5.7 | Unbounded knapsack in `Õ(n + t^(2−0.00175/6))`. | D |

Sections 2 and 3 combine Input A with classical reductions (model-checking
games; tropical cones and mean-payoff games). The proof of Theorem 3.2 is
self-contained and also handles solutions with `−∞` coordinates. Sections 4
and 5 are new derivations.

## Scope

- Theorem 2.4 is about model checking, not satisfiability. Rabin and Streett
  conditions are not covered.
- Theorem 4.2 approximates discounted values only. Exact comparison of a
  Shapley value with a rational threshold stays as hard as square-root sum.
  Concurrent reachability and mean-payoff games are not covered.
- Proposition 3.5 is polynomial in the bit model, not strongly polynomial.
- Theorem 5.2 inherits an unspecified ε from AF-F19.
- The exponents in Theorem 5.5 and Corollary 5.7 are the ones forced through
  Lemma 5.4. They are not optimized; the route through 3SUM was not tracked.
- 0/1 knapsack, tree sparsity, maximum consecutive subsums and ℓ∞-necklace
  alignment become truly subquadratic by the cited equivalences of Cygan,
  Mucha, Węgrzycki and Włodarczyk; no exponent is claimed for them.

## Running the checks

```
cd verification
python3 mu_calculus_check.py     # < 1 s
python3 shapley_check.py         # ~ 2 s
python3 finegrained_check.py     # < 1 s
python3 tropical_check.py        # ~ 80 s
```

Python 3 standard library only; fixed seeds. Each script ends with `OK` and
raises an `AssertionError` otherwise. The scripts test the reductions of the
paper on small random instances. They do not test Inputs A–D, whose
algorithms are not reproduced here.

## Rebuilding the PDF

```
pdflatex paper.tex && pdflatex paper.tex
```

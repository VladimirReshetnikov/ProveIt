# Random-access time in two-thirds-power space

A paging theorem for weighted-path evaluation, with consequences for word
RAMs, pointer machines, multidimensional Turing machines and time lower
bounds for linear space. Delivered 2 December 2026 against ProveIt commit
`953ad87`.

Every theorem is **conditional on one catalogued lemma** (Input W below),
which is quoted and not proved here.

## Contents

| Path | What it is |
| --- | --- |
| `paper.tex`, `paper.pdf` | The paper (13 pages): statements and full proofs. |
| `verification/sam.py` | Executable model of single-access machines, pagings, visits and entry records; a small word RAM, tape machines, a planar walker. |
| `verification/dag.py` | The word graph of the paging theorem: local maps, semantic values, evaluation, exact weights, the parameter choice of Theorem 4.1. |
| `verification/catalytic_toy.py` | Toy register procedure over GF(8) following Appendix A (orientation only). |
| `verification/verify.py` | Runs all checks (about a minute; `--quick` for about ten seconds). |
| `verification/verification_output.txt` | Recorded output of `verify.py`. |
| `SOURCES.md` | Exact catalogue locations, what was read, and the novelty check. |

## Imported input (assumed, not proved here)

**Input W.** OpenAI family 137, entry 137.1 (*Simulating One-Tape Time in
Two-Fifths-Power Space*), Lemma `lem:weighted-evaluation`, as stated in
`docs/theorems/web/openai/theoretical-computer-science/137-one-tape-time-simulation-in-two-fifths/137.1-…md`.
For an implicitly given acyclic graph of `d`-bit words with base, ordinary
and "history" vertices, the value of a word `V` is computable in
`O((d + W(V) + 1)·polylog T)` space, where `W(V)` is the largest weight of a
dependency path: ordinary edges and the edge to the history `H` weigh 1,
edges from a history vertex to its page words `A_i` weigh `g + 1`, with `g`
the number of guessed bits. The catalogue reports a Lean formalization of the
family's one-tape theorem; it was not replayed here.

## Results (all assuming Input W)

| Result | Statement |
| --- | --- |
| Theorem 4.1 (paging theorem) | A machine whose controller has `polylog T` bits and which accesses one memory cell per step is simulated for `T` steps in space `O((d + σ^{3/2}·V̂·d^{-1/2})·polylog T)` whenever its accesses make at most `V̂` visits to pages of at most `d` bits. `σ = O(polylog T)` is the record length. No locality of the access pattern is used. |
| Theorem 5.2 | A word RAM with words of `O(log T)` bits, any finite repertoire of word operations computable in space `poly(w)`, is simulated for `T` steps in space `T^{2/3}·polylog T`. |
| Corollary 5.3 | `TIME_RAM[T] ⊆ DSPACE[T^{2/3}·polylog T]` for `T(n) ≥ n`, without constructibility. |
| Corollary 5.5 | The same bound for storage modification (pointer) machines. |
| Theorem 6.2 | One head on one `D`-dimensional tape (plus read-only input heads): space `T^{2D/(3D+2)}·polylog T`. This is `2/5` for `D = 1` (the catalogued one-tape theorem), `1/2` for `D = 2`, `6/11` for `D = 3`. |
| Theorem 6.3 | Any fixed number of tapes and heads of any fixed dimensions: space `T^{2/3}·polylog T`, independent of the dimension. |
| Corollary 7.1 | `DSPACE[s] ⊄ TIME_RAM[s^{3/2−ε}]` for space-constructible `s(n) ≥ n`; exponent `(3D+2)/(2D)` for one head in dimension `D`. |
| Corollary 7.2 | An explicit linear-space bounded halting problem `U` is not in `TIME_RAM[n^{3/2−ε}]`, and is not decided in time `n^{2−ε}` by a machine with one head on one two-dimensional tape. |
| Corollary 7.3 | Functions in `TIME_RAM[T]` have branching programs of size `2^{O(T^{2/3} polylog T)}`. |

The idea: the one-tape proof guesses the short messages a head carries
between long tape blocks and checks a guess block by block. The check never
uses that consecutive blocks are adjacent. Letting every history vertex
depend on the page words of *all* pages makes the word graph independent of
the run, so the data-dependent access pattern of a RAM needs no separate
treatment; the cost is counted in visits.

## Scope and limits

- **Conditional.** Input W is assumed. The reduction from it is proved in
  full in the paper.
- **Space only.** The simulations take time exponential in their space.
- **Exponent.** `2/3` is the balance point of this construction (Section 8
  shows other choices of its scales do not help). No optimality is claimed.
- **Multitape machines.** For one-dimensional multitape machines the theorem
  gives `T^{2/3}`, weaker than Williams's `√(T log T)`.
- **Not covered.** Unit-cost RAMs with unbounded registers; nondeterministic,
  randomized and alternating machines.
- **Lower bounds are stated with ε** because the catalogue does not specify
  the polylogarithmic factor of Input W.
- **Novelty.** Checked against the ProveIt catalogue and by a web search on
  2 December 2026 (see `SOURCES.md`). The manuscript behind family 137 was
  seen only through its catalogued statements and may contain extensions the
  catalogue does not list. Priority is not claimed.

## What the checks do and do not establish

`verify.py` tests the reduction on real machines:

1. the history identity evaluated literally as a sum over all `2^g` guesses
   in characteristic two (3.4 million guesses, exactly one accepted at each
   of 234 vertices), with a negative control;
2. word RAM programs (pointer chasing, insertion sort) evaluated from base
   words by the local maps alone, for several pagings and for the parameters
   Theorem 4.1 derives from `d`; 1245 perturbed guesses all rejected;
3. the exact weight `n_E(R+g+1) − 1` and the inequalities of Lemma 4.2;
4. the shift lemma in the plane and the balance of the exponents;
5. a toy implementation of the register procedure sketched in Appendix A,
   run on random word graphs with arbitrary history predicates.

They do **not** prove Input W, do not measure space at scale, and do not
replace the proofs in the paper.

## Running the checks

```
cd verification
python3 verify.py            # about a minute, ends with "failures: 0"
python3 verify.py --quick    # about ten seconds
```

Python 3.9 or later, standard library only.

## Rebuilding the paper

```
pdflatex paper.tex && pdflatex paper.tex
```

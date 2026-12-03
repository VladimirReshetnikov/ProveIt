# Real-algebraic completeness of asymptotic tensor conversion

Research archive — December 3, 2026.

## Result

Conditional on the Euclidean spectral-price theorem in the ProveIt web catalog, the canonical sparse star-wire asymptotic conversion threshold problem is co-exists-R-complete over every field. This closes the completeness question explicitly left open in the December 2 companion note. A grouping mask gives basis-permutation equivalence (not merely equal ranks) under every grouping into at most k parties, for fixed k and for k of order sqrt(log L) with polynomial sparse output. The separate precision family gives a doubly exponentially small nonzero conversion-rate deficit and an exponential bit lower bound for rational star-coordinate witnesses.

## Contents

- `paper.tex` — complete mathematical proof, theorem statements, dependencies and scope.
- `paper.pdf` — compiled nine-page paper.
- `verify_and_construct.py` — standard-library-only Python exact polynomial and tensor compiler, finite tests, explicit support exporter.
- `verification.txt` — actual test output.
- `example_sparse_pair.json` — small explicit 0–1 example on five parties, with branch lists and all nonzero basis tuples for both tensors. Its two tensors have 1,154 nonzero entries each; the included rational obstruction has p-q=-1/16, despite permutation-equivalence across every bipartition. This example illustrates the mask, not the long-chain precision lower bound.
- `SOURCES.md` — inspected repository sources and external inputs.

## Reproduction

Compile the manuscript with `pdflatex -halt-on-error paper.tex` twice (standard LaTeX packages).

Run exact checks:

```sh
python3 verify_and_construct.py --test --example example_sparse_pair.json
```

To compile a bounded ETR-INV instance, create `instance.json` containing, for example:

```json
{"n":3,"equations":[["one",0],["add",0,0,1],["inv",1,2]]}
```

The equation types are `one i` (x_i=1), `add i j h` (x_i+x_j=x_h), and `inv i j` (x_i x_j=1), with zero-based indices. All original x_i belong to [1/2,2].

```sh
python3 verify_and_construct.py --input instance.json --output pair.json --k 2
python3 verify_and_construct.py --input instance.json --output pair.json --k growing
```

By default, the compiler emits collected monomials and positive integer branch multiplicities; the exact explicit sparse size is reported. Add `--explicit` to enumerate every nonzero (default guard: one million entries per tensor; `--max-nonzeros` adjusts this guard). Branch multiplicities are not field scalars. Every stored support tuple has value one; absent tuples have value zero. The tensor party order is hub, leaves, anchor. Each branch has disjoint local basis blocks.

**Practical limitation:** the proof optimizes neither constants nor implementation speed. The certified chain is deliberately conservative and the mask can greatly increase coefficient mass. Even the three-variable ETR-INV example compiles to about 369 million nonzeros in each expanded tensor; only its collected polynomial was tested. The much smaller five-party example is fully materialized and checked. The polynomial-time reduction is a complexity-theoretic result and does not promise compact expanded outputs for small inputs. The full sparse enumeration is constructive and polynomially bounded in the reduction input, but may be impractical.

## Verification status

The proof uses the requested accepted Euclidean spectral theorem, standard Strassen comparison, bounded ETR-INV completeness, and the effective minimum bound cited in the paper. The new deductions are given mathematically. Exact finite tests check the chain, residual expansions, the full compiler in collected form, grouped profiles, and actual grouped support bijections on the small explicit example. The proof has not been formalized in Lean/Rocq, independently peer-reviewed, or audited for global literature priority. No repository files were changed.

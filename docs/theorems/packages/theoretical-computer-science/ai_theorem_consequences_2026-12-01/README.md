# Two consequences of recent AI-assisted theorems

Date: 1 December 2026.

Two short papers, each deriving a new statement from a theorem in the
`openai/math` or `anthropics/formal-math` collections. Both are **conditional on
the cited upstream theorems being correct**; those were taken as given and not
checked. Neither statement was found in the four source repositories.

## 1. `equal_gcd/` - Erdős's equal-gcd problem and the sunflower base

`f_r(N)` is the largest size of a subset of {1..N} with no r elements whose
pairwise gcds are all equal (Erdős Problem #535, 1964).

* **Theorem 1.2 (unconditional identity).**
  `log f_r(N) = (log b_r + o(1)) log N / log log N`, where `b_r = lim M_r(k)^(1/k)`
  is the Erdős-Rado sunflower base (possibly infinite).
* **Corollary 1.3.** Erdős's conjecture `f_r(N) <= N^(C/log log N)` is equivalent
  to the fixed-petal sunflower conjecture for the same r.
* **Corollary 1.4 (uses OpenAI's "An exponential bound for sunflowers", family 379).**
  Erdős's conjecture holds for every r, with
  `log(r-1) <= log b_r = O((log r)^4 (log log 2r)^(5/2))`.
* Theorem 1.5: for integers with at most k prime factors counted with
  multiplicity the extremal number is exactly `M_r(k)`.
* Theorem 1.6: an inequality valid for every N. Theorem 1.8: the analogue for
  F_q[t].
* Exact values of f_3, f_4, f_5 for N up to 66, 42, 32.

## 2. `enp_circuits/` - A superlinear circuit lower bound for E^NP

* **Theorem 1.5 (uses Claude's "A 2^o(n) time algorithm for 3-SAT", `eth/`).**
  Some language in E^NP needs more than `gamma * n * sqrt(log n)` gates over the
  full binary basis for infinitely many n. The ETH paper itself states only
  "no circuits of size O(n)".
* Theorem 1.4: the general transfer from 3-SAT time in the number of clauses
  to circuit size (uses only Jahanjou-Miles-Viola and the nondeterministic
  time hierarchy).
* Corollary 1.6: either multitape Turing machines need `Omega(n sqrt(log n))`
  steps for integer multiplication (via OpenAI's conditional lower bound), or
  E^NP needs circuits of size `n^(1+delta)`.

## Files

| Path | Content |
|---|---|
| `equal_gcd/paper.tex`, `paper.pdf`, `table.tex` | paper 1 (7 pages) |
| `equal_gcd/code/` | `verify_encoding.py`, `exact_f.py`, `constructions.py`, `check_omega.py`, `make_table.py`, `common.py` |
| `equal_gcd/data/` | recorded outputs (JSON), including extremal sets |
| `enp_circuits/paper.tex`, `paper.pdf` | paper 2 (4 pages) |
| `enp_circuits/code/check_tseitin.py`, `.out` | checks for paper 2 |
| `AUDIT.md` | what was and was not checked; novelty search; known weak points |
| `SHA256SUMS` | checksums |

Rebuild: `pdflatex paper.tex` twice in each folder. The scripts need Python 3
with NumPy and SciPy (HiGHS); run them from their `code/` folder.
`exact_f.py 3 66 ../data/f3.json` takes tens of minutes; the others take
seconds to a few minutes.

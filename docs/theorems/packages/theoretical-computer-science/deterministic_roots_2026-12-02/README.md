# Deterministic square roots and cube roots modulo a prime in quasi-quadratic time

Research note, 2 December 2026.

## Files

| File | Content |
|---|---|
| `paper.pdf`, `paper.tex` | the note (6 pages), with proofs |
| `code/roots.py` | both algorithms, with a counter of multiplications modulo p |
| `code/verify.py` | seven checks |
| `code/verification_output.txt` | recorded output of the full run (0 failures) |
| `SOURCES.md` | what is quoted from where |

## Result

`p` is a prime of `n` bits; `n_2(p)`, `n_3(p)` are the least primes that are
not a square, not a cube, modulo `p`.

- **Theorem 1.1 (square roots).** A deterministic algorithm, correct for every
  prime with no hypothesis, using
  `O(M(n)(n + e log e)) + O(M(L) log L + M(n) log L)` bit operations,
  `L = n_2(p)`, `2^e || p - 1`.
- **Theorem 1.2 (cube roots).** The same with `L = max(n_2(p), n_3(p))` and
  the 3-adic valuation added.
- **Corollary 1.3.** Under the Riemann hypothesis for Dirichlet L-functions
  (the input theorem of `Analysis/GeneralizedRiemannHypothesis`), both run in
  `O(n^2 log^2 n)` bit operations for every prime.

| | one candidate at a time (same hypothesis) | this note |
|---|---|---|
| square roots | `n^(3+o(1))` | `O(n^2 log^2 n)` |
| cube roots | `n^(4+o(1))` by exponentiation, `n^(3+o(1))` by symbols | `O(n^2 log^2 n)` |

How: all candidate non-residues are tested at once without arithmetic modulo
`p`. One remainder tree gives `p` modulo every small prime; quadratic
reciprocity, or cubic reciprocity in `Z[omega]` after factoring `p` there,
turns the symbols around. A divide-and-conquer discrete logarithm replaces
the quadratic Tonelli–Shanks loop.

## Limits

- The gain is in the proved worst case. Typical primes have tiny least
  non-residues, and no prime with `n_2(p)` much above `log p log log p` is
  known, so for square roots the textbook worst case cannot be exhibited.
- For cube roots it partly can: on constructed 646-bit primes the textbook
  search alone uses 51,198 multiplications modulo `p`, the whole new
  algorithm 4,818.
- The literature search was brief. The ingredients are standard, and the
  square-root case may be folklore.
- The implementation uses Python integers, so the checks cover correctness
  and multiplication counts, not bit complexity.
- Proofs written and checked by one author; no independent review.

## Running the checks

```
cd code
python3 verify.py --quick     # a few seconds
python3 verify.py             # about 3 minutes
```

Standard library only.

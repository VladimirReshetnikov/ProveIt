# Zero-free intervals for power frequencies

Research note, 2 December 2026. It improves the upper bound in an open
question of the ProveIt article on Dirichlet GRH (section `zfg`, "Square
frequencies"; Question 2 of Kozma and Oravecz), and contains review notes on
the directory `Analysis/GeneralizedRiemannHypothesis`.

## Files

| File | Content |
|---|---|
| `paper.pdf`, `paper.tex` | the note (7 pages), with full proofs |
| `REVIEW.md` | review notes on `Analysis/GeneralizedRiemannHypothesis` |
| `SOURCES.md` | what was taken from where, and how closely each source was read |
| `verification/verify.py` | six numerical checks |
| `verification/verification_output.txt` | recorded output of the full run |

## Result

`M(A)` is the length of the longest interval of R/Z on which a nonzero real
trigonometric polynomial with frequencies in `A` has no zero.
`M_N = sup_K M({N^d, ..., (N+K)^d})`.

**Theorem 1.1.** For every `d >= 2`,

```
limsup N^(d-1) M_N  <=  kappa_d
kappa_d = [ (1 - 3^(-(d-1)/d)) + (1 - 3^(-1/d)) (3^(-(d-1)/d) - 5^(-(d-1)/d)) ] / (2(d-1))
```

For squares `kappa_2 = (1/2)(1 - 1/sqrt 3)(1 + 1/sqrt 3 - 1/sqrt 5) = 0.238826`.
The article has `sqrt 3 - 3/2 = 0.232051 <= liminf` and `limsup <= 21/62 = 0.338710`.
The window for the limit goes from width 0.1067 to 0.0068.

| d | lower (article) | new upper | old upper (article) |
|---|---|---|---|
| 2 | 0.232051 | 0.238826 | 0.338710 |
| 3 | 0.134884 | 0.140449 | 0.250000 |
| 4 | 0.095167 | 0.099140 | 0.166667 |
| 8 | 0.043730 | 0.045377 | 0.071429 |

**Theorem 1.2.** For bands with `H/N -> tau`, the same bound with the
integral cut at `1 + tau`.

Unconditional. No result of the article is used in the proofs; its lower
bounds are quoted for comparison.

## Limits

- The theorem is a limsup bound. It does not show that the limit exists.
- `kappa_d` is not sharp: a discretised linear programme with three-point
  blocks gives about 0.2352 for squares (numerical, not proved).
- The construction converges very slowly. Carried out at `N = 800` it gives
  `0.295/N`, not `0.239/N`, because the perturbation lemma is only
  qualitative.
- Direct linear programming for `N <= 20` (band `K = 3N`) puts `N*M` within
  1.0% to 1.4% of the prefix lower bound, so the true limit is probably in
  the lowest part of the window. One run at `N = 24` gave a ratio of 1.0012,
  out of line with the trend; I could not tell whether that is real or a
  solver artefact, and left it out.
- The proof was written and checked by one author. No independent review.

## Running the checks

```
cd verification
python3 verify.py --quick     # about 20 seconds
python3 verify.py             # about 4 minutes
```

Requires `numpy` and `scipy` (HiGHS through `scipy.optimize.linprog`).

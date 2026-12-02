# Erdős problem 1141 under Dirichlet GRH

**Result.** Assume the Riemann hypothesis for the Dedekind zeta functions of real quadratic
fields (a special case of RH + GRH for Dirichlet L-functions, the source theorem of
`Analysis/GeneralizedRiemannHypothesis`). Then the integers n such that n - k^2 is prime for
every k >= 1 with gcd(k, n) = 1 and k^2 < n are exactly 1 (vacuously) and the 41 terms of
OEIS A214583. The largest is 1722.

Status in the article's convention: *uses Dirichlet GRH*. The hypothesis itself was not
verified here.

## Structure of the proof

| Range | Method | Uses GRH? |
|---|---|---|
| n > 10^13 | explicit Chebotarev (Grenié-Molteni, Cor. 1.2) gives an odd prime p <= log^3(4n), p not dividing n, with n a square mod p; an exact window sieve gives an odd k prime to n with p dividing n - k^2 > p | yes, only for the prime p |
| n <= 10^13 | exhaustive depth-first search over residues of n modulo 3, 5, ..., 59, then a direct test of the definition | no |

## Files

| File | Content |
|---|---|
| `erdos1141_grh.tex`, `.pdf` | the paper |
| `code/verify_analytic.py` | checks the three numerical statements used for n >= 10^13 (needs numpy) |
| `code/search.c` | the exhaustive search |
| `code/brute.c` | direct check of the definition for small n |
| `outputs/` | recorded outputs of all runs |

## Reproducing

    python3 code/verify_analytic.py
    gcc -O2 -o brute code/brute.c && ./brute 1000000000        # about 1 GB of memory
    gcc -O2 -o search code/search.c
    ./search 10000000 1000 29                     # self-test: must print FOUND 1722 only
    for b in "0 0" "0 2" "0 3" "0 4" "2 0" "2 2" "2 3"; do ./search 10000000000000 1000000 997 $b; done

The seven search runs took about 35 CPU-minutes in total.

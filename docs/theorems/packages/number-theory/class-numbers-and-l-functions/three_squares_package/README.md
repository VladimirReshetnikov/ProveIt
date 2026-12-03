# Sums of three positive squares (uses Dirichlet GRH)

**Theorem.** Assume the Riemann hypothesis for the Dedekind zeta function of every
imaginary quadratic field (a special case of GRH for Dirichlet L-functions).
A positive integer n is a sum of three positive squares if and only if n is not of
the form 4^a(8b+7) and not of the form 4^a t with
t in {1, 2, 5, 10, 13, 25, 37, 58, 85, 130}.

## Proof structure

| range | argument | status |
|---|---|---|
| 4 divides n | reduce to n/4 | unconditional |
| m = 3 mod 8 | primitive representation has no zero coordinate | unconditional |
| m = 1,2 mod 4, m >= N0 = 169,390,225 | Grenie-Molteni explicit Chebotarev gives an odd split prime p < sqrt(m), p not dividing m; the reduced form (p, 2b0, c) has order > 2; Gauss R_3 = 12h(-4m) and genus theory give more primitive representations than can lie on coordinate planes | uses GRH |
| n <= N0 | exhaustive search (`code/sq3.c`) | computer |

## Files

- `three_positive_squares_grh.tex`, `.pdf` - the paper
- `code/threshold.py` - finds X0 = 13014 and evaluates both sides of the inequality
- `code/sq3.c` - exhaustive check of all n <= N
- `outputs/threshold_output.txt`, `outputs/sq3_output.txt` - recorded outputs

## Reproduce

    python3 code/threshold.py
    gcc -O2 -o sq3 code/sq3.c -lm && ./sq3 169390225

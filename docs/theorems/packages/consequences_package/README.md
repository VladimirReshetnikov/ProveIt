# Consequences package, 1 December 2026

Two short papers deriving consequences of theorems claimed in `openai/math`, with the
scripts used to check the arithmetic.

**Status.** Every new statement here is conditional on the cited repository theorems, which
are used as black boxes and were not verified. The deductions themselves are complete. The
scripts are sanity checks, not proofs.

## Contents

| File | What it is |
|---|---|
| `congruent_numbers.tex` / `.pdf` | Main paper (7 pages). Inputs: OpenAI families 002 and 006. |
| `primitive_root_notes.tex` / `.pdf` | Short note (3 pages). Input: OpenAI family 029. |
| `code/` | Python scripts (need `cypari2`; `queneau_check.py` needs nothing). |
| `outputs/` | Recorded output of each script. |

## Main paper: the congruent number problem

With E_n : y^2 = x^3 - n^2 x, tau_n Tunnell's number, M_n Monsky's matrix, t the number of odd
primes dividing n:

- **Theorem 1.** Congruent numbers have natural density exactly 1/2. 100% of integers with
  squarefree part 5, 6, 7 mod 8 are congruent; 100% with squarefree part 1, 2, 3 mod 8 are not.
- **Theorem 2.** If M_n is nonsingular, n is not congruent and Sha(E_n) is finite of odd order.
  If M_n has corank 1, n is congruent, E_n has rank exactly 1, Sha(E_n) is finite of odd order,
  and L'(E_n,1) is given by an explicit formula.
- **Theorem 3.** If L(E_n,1) != 0 then #Sha(E_n) = (tau_n / 2^t)^2.
- **Theorem 4.** If tau_n = 0 and Sha(E_n)[p^infinity] is finite for one prime p, then n is congruent.
- **Corollary 5.** 2^t divides tau_n, and tau_n / 2^t is odd exactly when M_n is nonsingular.

Relation to the literature: the non-congruent half of Theorem 1 is already unconditional
(Smith). The other statements were, to my knowledge, known only under BSD or with extra
hypotheses; I did not do a full literature search on the 2-adic divisibility in Corollary 5.

## Note: four infinitude statements from Artin's conjecture

Infinitely many Queneau numbers; infinitely many deck sizes where the in-shuffle is one cycle;
infinitely many cyclic numbers in every non-square base; all-one polynomials of prime length
irreducible over F_2 infinitely often. Each comes with the lower bound c x / (log x)^2.
These are immediate once family 029 is granted; the note gives the short proofs.

## Reproducing the checks

    pip install cypari2
    python3 code/cong_check.py 700     # local data, Tunnell's formula, Sha formula, Monsky parity
    python3 code/rank1_check.py 110    # rank-one BSD quotient for s(n) = 1
    python3 code/monsky_vs_pari.py 3000 # Monsky rank against PARI ellrank
    python3 code/table2.py             # Monsky rank by residue class, up to two odd primes
    python3 code/stats.py 200000 4000  # Selmer-rank statistics, orders of Sha
    python3 code/queneau_check.py      # Queneau, shuffle and all-one-polynomial criteria

## Directions examined and dropped

- Seymour's second-neighbourhood theorem (family 173): the weighted and dual forms and the
  directed-triangle corollary for minimum in- and out-degree n/3 are already in the source
  manuscript.
- Brakensiek-Guruswami dichotomy for promise graph homomorphism from family 106 (colouring
  3-colourable graphs) or family 105 (2-to-1 games): no black-box reduction from (K_3, K_c) to
  (C_k, K_c) is known, and the Dinur-Mossel-Regev gadget has no symmetric noise operator for
  odd cycles. Not derivable this way.
- Projections of self-similar sets from family 148, Hausdorff versions of family 022, GRH
  consequences for Dirichlet L-functions and totally real / CM fields: already covered by
  existing ProveIt packages or by the source manuscripts.

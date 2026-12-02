# Finite fields in deterministic polynomial time

Irreducible polynomials, nonresidues and factoring over extension fields,
derived from the catalogued deterministic factorization over prime fields.
Delivered 2 December 2026 against ProveIt commit `b95cab0`.

## Contents

| Path | What it is |
| --- | --- |
| `paper.tex`, `paper.pdf` | The paper (6 pages): statements and full proofs. |
| `verification/ffield.py` | Implementation of every reduction in the paper, plus a stand-in factoring oracle that records its calls. |
| `verification/check.py` | Test suite. |
| `verification/output.txt` | Recorded output of `check.py`. |

## Imported input (assumed, not proved here)

**Input A.** OpenAI family 142, `web/openai/theoretical-computer-science/142-…/142.1-…md`,
Theorem `thm:factorization`: a deterministic algorithm factors a degree-`d`
polynomial over `F_p` completely in `O(((d+1)⌈log₂ p⌉)^(10^12))` bit
operations. The catalogue lists no Lean declaration for this family; its
manuscript relies on a zero-free strip for Hecke L-functions of cyclotomic
fields from a companion paper.

## Results

| Result | Statement |
| --- | --- |
| Theorem 1.1 | Given a prime `p` and `n ≥ 1`, a monic irreducible polynomial of degree `n` over `F_p` is constructed deterministically in `(n log p)^O(1)` bit operations, with at most `(n+1)·log₂ p` calls to the factoring algorithm, each on a polynomial of degree at most `max(4, n(n−1))`. No call is made when `n` is a power of `p`. |
| Theorem 1.2 | Given `F_q = F_p[x]/(g)` of degree `k` and `f ∈ F_q[y]` of degree `n`, the complete factorization of `f` is computed deterministically in `(nk log p)^O(1)` bit operations, with at most `n` calls to the factoring algorithm, each on a polynomial of degree at most `n` that splits into distinct linear factors over `F_p`. |
| Lemma 3.1 | One call finds a `q`-th root in `K` of an element that generates `K` over `F_p`. |
| Lemma 3.2 | A generator of the `q`-Sylow subgroup of `F_p(ζ_q)*`, hence a `q`-th nonresidue `c` with `x^(q^e) − c` irreducible for all `e`. |
| Corollary 6.2 | Quadratic nonresidues modulo `p` in `(log p)^O(1)`; `q`-th nonresidues in `(q log p)^O(1)`; roots in `F_(p^k)` given only `p` and `k`; solutions of `x² + d·y² = p`. |

## Scope

- The reductions are classical in substance (Berlekamp 1970, Adleman–Lenstra
  1986, Shoup 1990). The paper proves them in full in the form needed: the
  oracle is asked only about polynomials over the prime field, and the call
  counts and degrees are explicit. The new statement is the unconditional
  conclusion under Input A.
- The final exponent is dominated by the `10^12` of the input. The result is
  a polynomial-time statement, not a practical algorithm.
- Not obtained: primitive roots modulo `p`, discrete logarithms.

## Running the checks

```
cd verification
python3 check.py        # about 20 s, prints five lines and OK
```

Python 3 standard library only; fixed seeds. The script

1. constructs irreducible polynomials for 521 pairs `(p, n)`, `p` from 2 to
   `2^127 − 1`, and certifies each by Rabin's test, which shares no code with
   the construction; it also checks the call and degree bounds of Theorem 1.1;
2. checks the order of the nonresidue of Lemma 3.2 for 91 pairs `(p, q)`;
3. checks 35 composed sums (Lemma 5.1);
4. refactors 60 polynomials with known factorization over ten extension
   fields (Theorem 1.2);
5. checks nonresidues, square roots and `p = x² + d·y²` for sixteen primes.

The factoring oracle in `ffield.py` is a standard randomized routine used as
a black box. The tests exercise the reductions. They do not test Input A,
whose algorithm is not reproduced.

## Rebuilding the PDF

```
pdflatex paper.tex && pdflatex paper.tex
```

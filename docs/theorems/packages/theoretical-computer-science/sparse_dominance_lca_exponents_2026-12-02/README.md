# Closed-form exponents for sparse matrix multiplication, dominance products and lowest common ancestors

Research note prepared for the ProveIt theorem collection, 2 December 2026.

## Input

One catalogued statement, used as a hypothesis (ProveIt web catalogue, commit `b95cab0`):

**Input C** (OpenAI family 379, formalization scope "Matrix multiplication", Lean declaration
`rectangular_exponent`). Over every field, for weights `x >= y >= z > 0`,

    omega(x, y, z) = x + y + max(0, (x+y)z - xy)^2 / (4xyz).

In particular `omega = 9/4` and the dual exponent is `1/2`.

## Results

All running times are `n^{e+o(1)}`.

| | Statement | Exponent |
|---|---|---|
| Theorem 1.1 | product of two `n x n` matrices with `m_A m_B = n^{2 sigma}` nonzeros | `2` for `sigma <= 5/4`; `(6 sigma + 1 - sqrt((2 sigma - 1)^2 - 2))/4` for `5/4 <= sigma <= 13/8`; `9/4` beyond |
| Theorem 1.1, lower bound | any arithmetic algorithm, `m_A = m_B = n^sigma`, `1 <= sigma <= 2` | `max(2, omega(1, sigma-1, 1))`; matches the upper bound for `sigma <= 5/4` and at `sigma = 2` |
| Theorem 1.2 | dominance product of two real `n x n` matrices | `(13 - sqrt 7)/4 = 2.58856...` |
| Theorem 1.3(a) | minimum witnesses of a Boolean matrix product | `5/2` |
| Theorem 1.3(b) | lowest common ancestors for all pairs in a DAG | `5/2` |
| Lemma 3.1 | tail of the sorted outer-product sizes: `sum_{k>l} a_k b_k <= m_A m_B / (4 l)` | constant `1/4` is sharp |

The algorithms are the classical ones (Yuster-Zwick; Matousek in Yuster's rectangular form;
Czumaj-Kowaluk-Lingas). The note solves their balancing equations exactly under Input C,
proves the tail estimate with its sharp constant, and adds the dense-embedding lower bound.
The upper bounds are not claimed optimal outside the ranges stated in Theorem 1.1.
Remark 5.1 lists three further exponents obtained by plain substitution
(`m^{18/13}` triangles, `n^{21/8}` (max,min)-product, `n^{9/4}` linear programming).

Relation to the collection: `asymptotic_sum_formula` already records Zwick's `mu = 1/2` and the
clique exponents; none of the statements above appear there or in the other packages.

## Contents

    paper.tex, paper.pdf            the note (6 pages)
    verification/
      exponents_check.py            exact rational / 60-digit checks of every exponent identity,
                                    and the comparison table of Section 3
      algorithms_check.py           the three algorithms with the dense rectangular product as a
                                    black box, tested against the definitions on random instances;
                                    Lemma 3.1 with constant 1/4 and its extremal family
      outputs/                      recorded outputs of both scripts

## Running

    python3 verification/exponents_check.py
    python3 verification/algorithms_check.py

Python 3.8+, standard library only; a few seconds each. Each script ends with `OK`.

The scripts test the derivations in the note. They do not test Input C.

    pdflatex paper.tex   (twice)

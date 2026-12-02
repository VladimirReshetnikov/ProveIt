# Artin L-functions cut out by totally real and CM fields

Contents

- `paper.pdf`, `paper.tex` — the note (11 pages). Build: `latexmk -pdf paper.tex`.
- `SOURCES.md` — repository commits and theorem names the note relies on.
- `verify/` — numerical sanity checks (they prove nothing):
  - `run_zeros.py`, `zeros.gp` → `zeros_output.txt`: zeros of seven sample L-functions on the critical line,
    compared with an argument-principle count of all zeros in the strip (Table 1); the identity
    zeta_{Q(2^(1/3))}/zeta = L(eta(6z)eta(18z)) for n <= 3000; Example 5.3 for p <= 1500.
    Needs `pip install cypari` (PARI/GP 2.15). Runs in a few seconds.
  - `induction_check.py` → `induction_output.txt`: Artin-induction form of Proposition 2.3 for
    S3, A4, Q8, SL2(F3), GL2(F3), SL2(F5). Needs `numpy`.

Status of the statements

- Tag [U]: proved in the note with no hypothesis (Theorem A(i),(iii), Propositions 2.3, 2.4, 5.1).
- Tag [AX]: assumes the Axiom Math Lean theorem `totallyReal_uniformSign`, which itself assumes three
  published theorems as axioms.
- Tag [OA]: assumes Theorem 1.1 of OpenAI's 7/8 manuscript.
- Theorem D transfers published "under GRH" theorems; the note argues that their hypotheses are instances of [AX].
  The original papers were consulted through abstracts and quoted statements, not line by line.

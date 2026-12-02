# Erdős problem 1140 and n - a x^2 for a <= 100, under Dirichlet GRH

S_a = { n >= 2 : n - a x^2 is prime for every integer x >= 0 with a x^2 < n }.

**Result.** Assume the Riemann hypothesis for the Dedekind zeta functions of real quadratic
fields. Then S_a is determined for every a <= 100. In particular
S_2 = {2, 5, 7, 13, 31, 61, 181, 199} (Erdős problem 1140, with no exceptional element).
For odd a the set is elementary and unconditional. Status: *uses Dirichlet GRH* (even a).

| File | Content |
|---|---|
| `erdos1140_grh.tex`, `.pdf` | the paper (table of all even a <= 100) |
| `code/thresholds.py` | computes X0(a) and N0(a) from inequality (2) of the paper |
| `code/quad.c` | computes S_a up to N (search plus direct test; option `brute`) |
| `outputs/thresholds_output.txt` | a, X0(a), N0(a) |
| `outputs/search_output.txt` | S_a for a = 1..100, searched up to N0(a) |

Reproduce:

    gcc -O2 -o quad code/quad.c
    python3 code/thresholds.py 100 | while read a X N; do ./quad $a $N; done
    ./quad 2 3000000 brute        # direct test of the definition

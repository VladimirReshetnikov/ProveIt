# Sources and audit trail

Retrieved using the GitHub connector on 30 November 2026.

| Repository | File inspected | Git blob SHA |
|---|---|---|
| AxiomMath/erh-totally-real | [README.md](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md) | `45d32957cf2ea12564176713cbfa745dd514d4a5` |
| AxiomMath/erh-totally-real | [main.lean](https://github.com/AxiomMath/erh-totally-real/blob/main/main.lean) | `1c51bd49311f6a23690c9d8a4d2de4bff6c333cc` |
| anthropics/formal-math | [README.md](https://github.com/anthropics/formal-math/blob/main/README.md) | `3f0629d9ea71b866bfb52913c78a0309cddea0b1` |
| openai/math | [CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md) | `7d4a8770643439016a70f23a4524d0ebacc78900` |

The exact dependency is AxiomMath's `LiteratureERH.totallyReal_normTwist` and `LiteratureERH.cm_normTwist`. Their public statements are for the pole-removed Hecke function and the half-plane Re(s)>1/2. The README records three external axioms, from Yuan–Zhang, Dasgupta–Kakde, and Dasgupta–Kakde–Silliman–Wang. These are accepted as part of the stated premise. No assumption of a GRH for arbitrary Artin L-functions is made. Classical Hecke completion and functional equation give the critical line statement needed in the note.

The Anthropic README and OpenAI catalogue were surveyed for alternative inputs. Neither is needed for this particular deduction. No upstream builds were run; no repositories were modified.

## Prior art checked

- Mantilla-Soler, *Density questions on arithmetic equivalence*, Proc. AMS 151 (2023), 2783–2794, [DOI](https://doi.org/10.1090/proc/16171), [arXiv](https://arxiv.org/abs/2106.01166). Theorem 5.7 gives a GRH-based finite test in normal-closure parameters.
- Yang, *Density problems related to the ideal counting functions of number fields*, Acta Arith. 224 (2026), 353–362, [publisher abstract](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/224/4/116531/density-problems-related-to-the-ideal-counting-functions-of-number-fields), [DOI](https://doi.org/10.4064/aa251014-28-4). Establishes the unrestricted density bound 2/n^2.
- Perlis, *On the equation zeta_K(s)=zeta_K'(s)*, J. Number Theory 9 (1977), 342–360.

The bibliography in the paper additionally points to standard references for analytic and algebraic number theory. This is a targeted prior-art check, not a complete review of the effective Artin L-function or arithmetic-equivalence literature. The novelty and optimality of the new estimates have not been certified independently.

## Local verification

- LaTeX compiled twice with `pdflatex -interaction=nonstopmode -halt-on-error`; no overfull boxes or unresolved-reference warnings on the second run.
- PDF rendered and page layout inspected.
- Python checks passed for S_3 through S_6, both parity cosets, and all 9,590 eligible primes through 100,000 in the quadratic-field example.
- The finite checks provide sanity checks only. The proof is the manuscript, conditional on the accepted norm-twist ERH result.

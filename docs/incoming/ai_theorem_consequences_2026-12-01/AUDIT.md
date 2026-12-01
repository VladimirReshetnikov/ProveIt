# Audit notes

## Status of the inputs

| Input | Source | Used for | Checked here? |
|---|---|---|---|
| Exponential sunflower bound, Theorem 1.1 | `openai/math`, family 379 (24 Nov 2026); Lean covers the qualitative form "for each r a constant C_r" | paper 1, Corollaries 1.4 and 1.7 only | no |
| #3-SAT in 2^(C m / sqrt(log m)) steps | `anthropics/formal-math/eth`, Main Theorem / Corollary 11 (Lean) | paper 2, Theorem 1.5 | no |
| Multiplication lower bound under variable-count Weak ETH | `openai/math`, family 379 | paper 2, Corollary 1.6(a) only | no |
| Local reductions (Jahanjou-Miles-Viola, Theorem 1) | published; statement taken from arXiv:1311.3171 | paper 2 | statement read from the arXiv abstract page and a machine summary of the PDF, not from the PDF itself |
| Nondeterministic time hierarchy; Rosser-Schoenfeld p_n bound; Erdős-Rado | published, standard | both | quoted from memory |

Everything else in paper 1 (Theorems 1.2, 1.5, 1.6, 1.8, Corollary 1.3) is
proved in the paper without the AI-generated inputs.

## Computational checks (all passed)

* `verify_encoding.py`: S(gcd(a,b)) = S(a) ∩ S(b) for all a,b <= 1500;
  gcd-sunflower <=> set sunflower on all 3-subsets of [110], 4-subsets of [44],
  5-subsets of [26]; the smooth/rough bound on Omega.
* `constructions.py`: block construction is gcd-sunflower-free (r=3,k<=7;
  r=4,k<=4; r=5,k<=3); product lemma on powers of the two-triangle family and
  on 275 random pairs; the non-uniform counterexample of Remark 2.5.
* `exact_f.py`: exact f_r(N) by integer programming, every instance solved to
  proven optimality, witnesses re-verified, and N <= 26 cross-checked by an
  independent exhaustive search.
* `make_table.py`: fibre bound of Theorem 1.6 on all extremal sets (262 cases).
* `check_omega.py`: optimum 6 (r=3) and 10 (r=4) for Omega <= 2 over the
  first eight primes.
* `check_tseitin.py`: 3000 random circuits; monotonicity; the constant gamma.

These checks test definitions and lemmas. They are no evidence for the
asymptotic statements, which rest on the written proofs.

## Novelty search and its limits

* Searched the four repositories for these statements: the sunflower paper
  does not mention the gcd problem; the ETH paper states "E^NP has no
  linear-size circuits" (its section 7) but no superlinear rate.
* erdosproblems.com/535 (read 1 Dec 2026) lists the problem as open and
  already records that a sunflower bound would imply Erdős's upper bound.
  So the *implication* behind Corollary 1.4 is known; what is added is the
  equality of constants, the equivalence, the exact Omega-statement and the
  write-up with the OpenAI theorem as input.
* The n*sqrt(log n) bound is a quantitative reading of the argument that the
  ETH paper cites; an expert would regard it as a direct sharpening.
* No systematic literature search beyond this was made. ProveIt was searched
  by file name only (sparse checkout).

## Points a referee should look at first

1. Paper 1, Proposition 4.1: the passage from `Q(t) <= N < Q(t+1)` to
   `t k_0 ~ log N / log log N`.
2. Paper 1, Theorem 1.8 lower bound: the choice of the degree D(t).
3. Paper 2: the exact form of the JMV theorem (v = Theta(l), locality for
   constant r) and the model of computation in which its "time T" is measured;
   polynomial factors do not matter for the argument.
4. Paper 2, "for large n" in the proof of Theorem 1.5 means
   n >= exp(1/gamma^2), which is astronomically large; the result is purely
   asymptotic, like its input.
5. The remark attributed to Abbott (paper 1, after Theorem 1.5) is quoted
   second-hand from the Formal Conjectures entry.

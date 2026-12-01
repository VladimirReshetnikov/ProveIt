# Deterministic identity testing in time 2^(n^o(1)) for arithmetic circuits and for the closure of VP

## What this is

A paper deriving a consequence that the source repositories leave open. Anthropic's
`formal-math/vp-vnp` paper states: "Lower bounds for the permanent have consequences for the
derandomization of polynomial identity testing [KI04], but we have not worked out what our bound
gives there." OpenAI's permanent lower-bound paper does not address it either. This paper works it out.

**Main theorem.** Assuming the permanent lower bounds of those two manuscripts, for every
sufficiently large N there is a set H_N of integer points, of size exp exp(O(sqrt(log N) log log N)) = 2^(N^o(1))
and computable deterministically in time of the same form, on which no nonzero polynomial in N
variables of degree at most N vanishes if it is computed, or only approximated (border
complexity), by an arithmetic circuit with at most N gates over a field of characteristic zero.

Consequences proved in the paper: deterministic identity testing, Edmonds's problem (rank of a
matrix of linear forms) and Exact Matching (Papadimitriou–Yannakakis) in time 2^(n^o(1)).

## Status

- Everything is conditional on the lower bounds in the source repositories, taken as correct,
  as requested. The paper lists exactly which statement each theorem uses (Appendix A).
  - Theorem 1.2 uses only the Anthropic bound, which is checked in Lean. It gives the exponent (log N)^(3/4).
  - Theorem 1.1 uses OpenAI's stronger bound, which that repository documents as not yet formalized.
  - Theorem 1.4 (quasi-polynomial size) is conditional on characteristic zero "admitting ports", which is not known.
- The derivation in this paper has not been formalized or refereed. The scripts are sanity checks, not proofs.
- The method is the Kabanets–Impagliazzo hardness-to-randomness argument. What is added: the
  guarantee at every large input length, explicit constants, the extension to approximating
  circuits with a self-contained root lemma, and the applications.
- The results are asymptotic only. With the unknown constants set to 1, the hitting set beats the
  trivial one only for log2 N above roughly 14,000.
- The third repository (AxiomMath, extended Riemann hypothesis for totally real fields) is not used.

## Contents

| File | Content |
|---|---|
| `paper/paper.pdf`, `paper/paper.tex` | the paper (12 pages) |
| `scripts/slp.py` | arithmetic circuits over Q(eps) with exact gate counting |
| `scripts/check_root_lemma.py` | runs the construction of Lemma 3.3 on five examples and verifies output and size bound symbolically |
| `scripts/generator.py` | the Reed–Solomon design and the generator of Definition 4.1; verifies Lemma 4.2 on 24 parameter pairs |
| `scripts/bounds_check.py` | spot checks of the inequalities in Sections 4–5; table of parameters for hypothetical constants |
| `scripts/pit_demo.py` | toy illustration of the black-box interface (no guarantee at toy size) |
| `scripts/output.txt` | recorded output of all scripts |

To rerun: `pip install sympy`, then `python3 <script>` inside `scripts/`. To rebuild the PDF: `latexmk -pdf paper.tex` inside `paper/`.

## Source commits read

- `anthropics/formal-math` 487d55985d80f85f6b749248c513ec43eae38336
- `openai/math` 3344da59991ed94f9ba711217b29c1d760badfa6
- `AxiomMath/erh-totally-real` c578e9b1b80b7d649bde82eb8f0ff02d176ae301

# Distinguishing primes and binary automata

Two research papers, with editable LaTeX, compiled PDFs, and finite verification programs. Start with the arithmetic paper for the prime-power classification. The automata paper is independent.

## Arithmetic equivalence

Open `arithmetic/distinguishing_primes.pdf`. Theorems 1 and 2 determine the degrees at which Yang's lower bound is attained, the smallest joint Galois closure at equality, and a forbidden interval above the endpoint. Theorem 3 bounds an individual distinguishing prime under the specified Dedekind-zeta hypotheses. These hold for the stated totally real and CM fields under the AxiomMath repository input. The density results and their examples have unconditional proofs.

- `arithmetic/distinguishing_primes.tex` is the main source. Keep `arithmetic/effective-part.tex` beside it.
- `arithmetic/check_affine.py` computes cycle decompositions directly and counts roots in the quintic example.
- `arithmetic/checks.txt` records the expected output.

## Automata

Open `binary/binary_liveness.pdf`. Theorem 1 gives two exponential state lower bounds for an explicit binary automaton with a single branching transition. Its two-way bounds use the relation-liveness theorems of OpenAI, family 129. The one-way state counts follow directly from the construction.

- `binary/binary_liveness.tex` is the complete source.
- `binary/check_liveness.py` compiles relation programs and independently constructs and minimizes small deterministic automata.
- `binary/checks.txt` records the expected output.

## Reproduce

With a standard TeX Live installation, from the unpacked archive run

```sh
latexmk -pdf -cd arithmetic/distinguishing_primes.tex
latexmk -pdf -cd binary/binary_liveness.tex
```

The checkers use the Python 3 standard library. Run them with assertions enabled, for example

```sh
python3 arithmetic/check_affine.py
python3 binary/check_liveness.py
```

The papers contain the proofs for all parameters and links to their primary sources. The computations verify representative finite instances. The new proofs are written in ordinary mathematics. The repository assumptions are identified separately in each paper.

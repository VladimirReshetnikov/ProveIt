# Turing-complete thermodynamics in fixed-degree bosonic systems

Research package prepared for Vladimir Reshetnikov, November 30, 2026.

## Main result

Accepting Theorem 1.1 of the OpenAI single-fold Diophantine representation
manuscript, the paper proves a uniform realization theorem for every computably
enumerable (c.e.) Turing degree. A fixed finite number of oscillator modes
suffices. Each Hamiltonian is an integer polynomial of degree at most five in
number operators (word degree at most ten in ladder operators), has the known
vacuum as its unique ground state, spectral gap exactly one, compact resolvent,
and an explicit polynomial upper bound for spectral counts.

At every positive computable inverse temperature its finite partition function
has precisely the Turing degree of the prescribed c.e. set. In particular, one
fixed Hamiltonian has halting-complete partition values. The same degree appears
in free energy and a one-mode vacuum measurement.

The paper also proves a finite-sublevel counting theorem for degree-five
integer polynomials, computable finite-time dynamics, computability after any
positive occupation penalty and no effective rate for removing that penalty,
and a separate robust fixed-precision thermal decision theorem.

## Read first

- **paper.pdf**: complete mathematical argument and prior-work comparison.
- **paper.tex** and **sections/**: complete editable LaTeX sources.
- **independent_review.md**: independent AI-agent mathematical review, with
  precise assumptions and limitations.
- **SOURCE_LOCK.json**: exact source repository commits and consulted blobs.
- **code/README.md**: reproducible compiler and verification instructions.
- **code/verification_results.json**: recorded successful verification.
- **VALIDATION.md**: what was checked and what was not.
- **SHA256SUMS.txt**: integrity checks for all packaged files except this hash
  manifest itself.

## Rebuild the paper

With a normal TeX Live installation containing the standard packages in
paper.tex, run from this directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The third pass is harmless and ensures the table of contents reflects final
pagination. No external figures, bibliography tool, shell escape, or network
downloads are required. In a complete installation, latexmk -pdf paper.tex is
another option.

## Reproduce the algebraic checks

Python 3.10 or newer and SymPy 1.12 or newer are sufficient. The recorded run
used Python 3.12.14 and SymPy 1.14.0.

```sh
python3 code/verify_construction.py
python3 code/diophantine_compiler.py code/examples/square_relation.json --output /tmp/square_compiled.json
```

The first command writes code/verification_results.json. The second compiles a
decidable toy relation. It does not construct an expanded universal halting
polynomial.

## Mathematical status

The accepted source is Theorem 1.1 of *Single-fold Diophantine representations*
in openai/math at commit 3344da59991ed94f9ba711217b29c1d760badfa6.
The source explicitly does not display numerical universal coefficients.
Accordingly, this package gives an existence theorem, a complete deduction
from that source, and an explicit compiler from any supplied single-fold
polynomial. It does not give a numerical universal mode count or coefficient
list.

The new infinite-dimensional and computability results have not been
formalized in Lean. Finite Python checks support implementation correctness;
they do not prove the accepted source theorem or undecidability.
The independent review is by a separate AI agent, not external expert peer
review.

Basic Diophantine oscillator encodings and noncomputable thermodynamics have
substantial prior literature. The candidate contribution is the simultaneous
restricted realization and the proved refinements. No claim of established
publication priority or independently accepted breakthrough status is made.

The Anthropic and AxiomMath repositories were examined in selecting the
direction; the proof here uses the OpenAI single-fold theorem and does not
require their results.


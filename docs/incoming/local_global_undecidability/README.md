# Undecidable rational points on everywhere locally soluble smooth quadratic complete intersections

Research note, 30 November 2026.

## Files

- `paper.tex` — complete LaTeX source, including proofs, references, scope and novelty limitations.
- `paper.pdf` — compiled research note.
- `compiler.py` — pure Python 3 implementation of the uniform quadratic-system construction, with bounded variable occurrence and exact checks.
- `example_no.json` — source polynomial x^2+1, which has no rational zero.
- `example_no_system.json` — compiled system for the preceding example, a smooth integral model with a point in every Z_p but no rational point.
- `verification.txt` — actual output from the compiler's self-test.

## Reproduction

    pdflatex -interaction=nonstopmode -halt-on-error paper.tex
    pdflatex -interaction=nonstopmode -halt-on-error paper.tex
    python3 compiler.py --self-test
    python3 compiler.py example_no.json > example_no_system.json

The compiler accepts JSON with `nvars` and a list of `terms`; each term has an integer `coefficient` and a list `exponents` of `nvars` nonnegative integers. The arity is counted explicitly for the polynomial-time estimate. Each output equation is represented by a list of pairs `[coefficient, variable_factor_list]`, where the empty factor list denotes a constant. All listed equations must be zero simultaneously. The `gates` list gives a topological order for evaluating auxiliary coordinates. `extend` evaluates these graph equations given base coordinates, and `local_point` computes a point modulo a prime power by Hensel lifting. Neither is a rational-point solver.

The self-test checks syntactic degree, coefficients, occurrence counts, graph correctness, and point existence for five source examples modulo p and p^3 for all 95 primes up to 500 (950 modular checks), including 2, 3, and 23. It also checks a rational witness with nontrivial invertible coordinates. These finite tests are not a machine formalization of the general proof.

## Dependencies and limitations

The computability conclusions assume OpenAI's claimed rational Hilbert tenth theorem and its Turing-degree strengthening (family 004, revised October 6, 2026). The constructive algebraic reduction itself does not depend on that claim. The paper proves a polynomial-time many-one reduction from rational Hilbert tenth instances to the promised class, not a many-one reduction from the halting set. The supplied Anthropic and AxiomMath catalogues were inspected, but no result from them is needed. Novelty is not certified by an exhaustive literature review. No Lean proof is included. The single-equation variant uses an effective Gröbner-basis search and has no polynomial-time complexity claim. The code implements the stronger integral quadratic complete-intersection construction, not the single-equation variant.

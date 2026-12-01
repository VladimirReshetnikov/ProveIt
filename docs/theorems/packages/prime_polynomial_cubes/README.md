# Growing-dimensional polynomial Hilbert cubes of completely split primes

The manuscript is a human-readable proof of a conditional consequence of the stipulated source results. It does not claim that the two imported results have been independently verified here or that the exact consequence has established research priority.

## Files

- `prime_cubes.tex`, `prime_cubes.pdf`: 8-page manuscript with explicit transfer constants, proof, source dependencies, and open questions.
- `cube_search.py`: Python 3 standard-library exact bitset search and independent verification of listed finite examples.
- `example_s3.json`: two proper 2-cubes with vertices split in the totally real splitting field of X^3-4X+1.
- `example_gaussian.json`: proper 3-cubes with vertices split in Q(i).
- `example_rational.json`: proper 3-cubes of rational primes.
- `verification.txt`: actual verification and compilation results.

## Reproduce

```sh
pdflatex -interaction=nonstopmode -halt-on-error prime_cubes.tex
pdflatex -interaction=nonstopmode -halt-on-error prime_cubes.tex
python3 cube_search.py --verify example_s3.json
python3 cube_search.py --verify example_gaussian.json
python3 cube_search.py --verify example_rational.json
python3 cube_search.py --lo 100000 --hi 500000 --dimension 2 --field s3
python3 cube_search.py --lo 100000 --hi 1000000 --dimension 3 --field gaussian
python3 cube_search.py --lo 100000 --hi 1000000 --dimension 3 --field rational
```

The search reports its total number of surviving bases and lists up to five examples. The independent verification checks all listed bases (not an exhaustive count of all surviving bases). The direct cubic-root check can be slow at large numerical inputs. No Lean formalization is supplied; the finite verification is not an asymptotic proof. The analytic input from OpenAI family 182 is the prime-argument result, distinct from the square-difference result covered by the repository's Lean scope note. The AxiomMath input includes its three external literature axioms. Anthropic's catalogue was reviewed but is not a proof dependency.

# Sums of three distinct squares (uses Dirichlet GRH)

**Theorem 1 (Shallit's conjecture, OEIS A004432).** n = x^2+y^2+z^2 with 0 < x < y < z
iff n is not 4^j(8k+7) and not 4^j s, s in
{1,2,3,5,6,9,10,11,13,17,18,19,22,25,27,33,34,37,43,51,57,58,67,73,82,85,97,99,102,
123,130,163,177,187,193,267,627,697}.

**Theorem 2.** With 0 <= x < y < z the exceptional set is
{1,2,3,6,9,11,18,19,22,27,33,43,51,57,67,99,102,123,163,177,187,267,627}
(no further exception; Halter-Koch left at most one).

**Corollary (OEIS A343099).** Every n = 3 mod 8 is a sum of three distinct odd squares except
3,11,19,27,43,51,67,99,123,163,187,267,627.

Hypothesis: enters only through the census of imaginary quadratic fields of class-group
exponent 1, 2, 4 (9, 56, 203 fields), Proposition cls:prop:small of the ProveIt GRH article.

## Files
- `three_distinct_squares_grh.tex`, `.pdf` - the paper
- `code/d3.c` - decides both properties for all n <= N
- `code/cand.c`, `code/census4.py` - fields of exponent dividing 4 with |D| <= 4e9 (needs cypari2)
- `code/gauss_check.py` - numerical check of the classical inputs and the key lemma, m <= 3000
- `outputs/` - recorded outputs (`d3_output.txt`, `census4_output.txt`, `gauss_check_output.txt`,
  `bruteforce_crosscheck.txt`)

## Reproduce
    gcc -O2 -o d3 code/d3.c -lm && ./d3 100000000
    gcc -O2 -o cand code/cand.c && ./cand 4000000000 > cand.txt && python3 code/census4.py cand.txt
    python3 code/gauss_check.py 3000

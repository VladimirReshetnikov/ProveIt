# Sharp heterogeneous Kronecker rank savings

Research package, 3 December 2026. Start with `paper.pdf` (9 pages).

## Result

Let T_i be arbitrary nonempty direct sums of rectangular matrix multiplication tensors over any field. Write L_i = log(asymptotic rank(T_i)), L = max L_i, and S = sum L_i - L. Then log(asymptotic rank of their grouped Kronecker product) is at least

```
L                         if 0 <= S <= L/4
S + L/2 + L^2/(16 S)       if L/4 < S < L/2
3(L+S)/4                  if S >= L/2.
```

For L=S=0 the value is zero. The lower envelope is sharp in the exponent for every finite prescribed profile, even with all matrix dimensions at least two. Every exponent between this envelope and L+S is attainable. The paper also proves an entropy-sensitive improvement for direct-sum batches and classifies equality for continuous singleton shapes. For two equal-rank tensors of rank N in the asymptotic sense, the best possible joint exponent is 3/2 rather than 2.

The results assume the exact rectangular exponent and direct-sum formula from the supplied catalog, as requested. They are about asymptotic tensor rank of grouped Kronecker products, not ordinary rank or the cost of executing independent matrix products as a direct sum. No named open problem is claimed solved.

## Files

- `paper.tex`, `paper.pdf`: complete proof, examples, assumptions, equality analysis, limitations, and further questions.
- `verify.py`: standard-library reference implementation, exact rational checks of the new formulas and sharp constructions, explicit small tensor-support checks.
- `verification.txt`: actual output of the verification script.
- `SOURCES.md`: source provenance and limited novelty screen.
- `Makefile`: reproducible LaTeX build and verification targets.
- `SHA256SUMS`: integrity manifest.

## Reproduce

Requires Python 3.9+ and ordinary pdfLaTeX with AMS packages, Latin Modern, geometry, microtype, xcolor, hyperref, booktabs and enumitem. No internet is needed to build or run the checks.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

The script checks 23,607 exact profiles for sharp attainment; 15,625 grid pairs for the inequality and equality criteria; 2,500 random rational multi-factor profiles; 7,070 price replacement cases; and 729 explicit small tensor-support product identities. It also checks all three displayed examples. The script does not independently verify the imported theorems, prove the continuous statements by enumeration, or machine-check the proof in Lean. The full mathematical argument is in the paper.

The topic and constructions were selected for this request. No GitHub modifications were made, no independent peer review was performed, and worldwide novelty is not established.

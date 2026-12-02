# Faster multiplication in incidence algebras of product posets

Research derivation, 2 December 2026.

## Main results

Conditional on the catalogued exact rectangular matrix multiplication theorem and the associated spectral hull:

* For the Boolean lattice of subsets of an n-element set, all 3^n interval coefficients of an incidence-algebra product can be computed in O_epsilon((c_*+epsilon)^n) field operations, where c_* = 3.5187786... and c_* < 3.518779. The direct algorithm uses 4^n products.
* An independent algorithm partitions the coordinates into two types in the ratio 13:12, using rectangular matrix multiplication as its backend. Its upper base is 3.519, with arbitrary fixed slack.
* A height-two poset obtained from a regular bipartite graph has an analogous upper bound. For fixed degree D and increasing product power, the upper exponent relative to the input length approaches one at rate O(log log D / (log D)^2) as D increases. The paper proves the sharp asymptotic value of the two-decomposition upper envelope, not a matching unrestricted rank lower bound.
* Unconditionally, over nonnegative real inputs with subtraction-free division-free arithmetic, exactly the number of weak triples is necessary and sufficient in nonscalar multiplication gates. In the Boolean case this is 4^n.

## Files

- `paper.tex`, `paper.pdf`: complete nine-page proof, arithmetic model, explicit constants, applications, references, and further research questions.
- `verify.py`: exact rational certificates and small-instance regression checks using only the Python standard library. The rectangular backend used in finite checks is naive.
- `verification.txt`: actual output of the verifier.
- `sources.md`: provenance, scope, and related-work notes.
- `Makefile`: build and verification commands.
- `SHA256SUMS`: original payload checksums.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

The PDF requires pdfLaTeX and common TeX Live packages (AMS, Latin Modern, microtype, booktabs, enumitem, xcolor, geometry and hyperref). A rebuilt PDF can differ in metadata and hash. No internet access is required for these commands.

The imported theorem is taken as correct as requested. The proof is not Lean-formalized or independently peer-reviewed. The exact rational checks certify the numerical inequalities; the finite tests do not implement or empirically verify the assumed fast algorithms. The upper bound is for fixed-field arithmetic with fixed accuracy slack, not a claim of practical performance, optimal unrestricted exponent, or worldwide publication priority. No changes were made to the GitHub repository.

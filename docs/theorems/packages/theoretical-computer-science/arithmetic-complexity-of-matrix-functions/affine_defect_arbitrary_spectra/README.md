# The affine-defect law for arbitrary spectra

Research derivation, December 3, 2026. Begin with `paper.pdf` (11 pages).

## Results

1. **Unconditional reduction.** For every fixed real symmetric spectral orbit and arbitrary prescribed values on the spectrum, let `d = min_{a,b} rank(F(A)-aA-bI)`. If `d>0`, a mixed-jet construction embeds a rectangular matrix multiplication tensor of dimensions `p × h × p`, with `p = Ω(n)`, `h = Ω(d)`, at every point of the orbit. Thus exact dense evaluation on any open chart requires at least its tensor rank divided by a fixed constant in the bounded-arity C² scalar-gate model. This does not require a bound on the number of distinct eigenvalues, a rational function, or a matrix-multiplication exponent premise.
2. **Optimal exponent.** For a supplied rational interpolant of subpolynomial degree without poles at the eigenvalues, the optimal global Las Vegas and deterministic local/dense-open exponents are exactly `ω(1,1,r)`, where `r = limsup log_n(max(1,d))`. Using the catalogued exact rectangular exponent as a premise, this equals 2 for `r ≤ 1/2` and `1+r+1/(4r)` otherwise.
3. **Simple spectra.** Every fixed nonaffine rational matrix function has deterministic worst-case exact dense evaluation exponent 9/4 on every simple real spectrum under the premise, including nearly scalar spectra. Squaring and inversion have defect equal to the total multiplicity outside the two largest eigenspaces (zero for a single eigenspace).
4. **Additional deterministic upper bound.** In the explicit rational numerator/denominator input model, a Wronskian seed guarantees a globally successful sketch at the same exponent. No bit complexity or matching lower bound for algorithms exploiting the pair encoding is asserted.

The main new proof idea is to insert a bilinear mixed-order skew generator into an orthogonal similarity path, so the complete input mixed derivative vanishes when the outer eigenvalues differ. The surviving coefficient is a determinant of three lifted spectral points. Packing noncollinear triples and interpolating each triple to a coordinate basis removes every such weight. A two-path gadget covers the dominant-multiplicity case. The upper algorithm sketches a polynomial numerator and incorporates the denominator into the small invertible middle matrix.

## Reproduction

- `paper.tex` / `paper.pdf`: full manuscript with proofs, comparisons, references, and research questions.
- `verify.py`: exact SymPy regressions, fixed seed; `verification.json`: actual output (5,380 assertions).
- `SOURCES.md`: source locations, assumptions, and novelty scope.
- `PROOF_AUDIT.md`: explicit proof-critical checks and limitations.
- `requirements.txt`, `Makefile`, `SHA256SUMS`: reproducibility and integrity.

```sh
sha256sum -c SHA256SUMS
python -m pip install -r requirements.txt
python verify.py
make pdf
```

Python 3.11+ and SymPy 1.14.0 were targeted; the recorded execution used Python 3.13. A standard TeX Live pdfLaTeX installation with AMS, Latin Modern, geometry, microtype, booktabs, array, enumitem, xcolor, and hyperref packages is sufficient. The verification program checks finite instances and exact identities; it is not a formal theorem checker or a test of the imported fast algorithms. No Lean verification or peer review is claimed. No GitHub files were changed.

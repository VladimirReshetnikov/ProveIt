# Programmable Hagedorn temperatures with computable spectra

Research note, December 1, 2026.

## Main result

Assuming the single-fold Diophantine representation theorem (OpenAI family
242, in ProveIt's `docs/theorems/web` catalog), a common finite-mode
integer-polynomial Hamiltonian architecture of degree at most five realizes
arbitrary computable sequences of spectral degeneracies up to a computable
polynomially bounded background. All members considered have a known unique
vacuum, known unique first excitation, exact unit gap, compact resolvent,
positive commuting terms on at most four modes, and computable spectral data.

The finite critical inverse temperatures are exactly the nonnegative reals
right-c.e. relative to 0', including examples of exact degree 0''. Positive
finite thresholds admit a convergent boundary precisely when they are
left-c.e. At the common computable threshold log(2), finite boundary Gibbs
values realize all c.e. degrees; boundary trace finiteness is Sigma^0_2-complete
in another uniformly computable family. A general effective-moment criterion
shows that computable multiplicities and finite noncomputable normalization
at a computable temperature force infinite mean energy and entropy. All
individual computable temperatures strictly inside the convergence domain
have computable normalization (not necessarily uniformly in the system).

## Files

- `paper.tex`, `paper.pdf`: complete proofs, comparisons, bibliography.
- `compiler.py`: exact generic gate compiler from a supplied polynomial
  already specialized at the program index and shifted to u=n-1.
- `example.json`, `compiled_example.json`: a decidable single-fold toy
  polynomial and its compiled circuit, not a universal example.
- `verify.py`, `verification.json`: finite, exact consistency checks and output.
- `sources.md`: sources surveyed, accepted inputs and novelty boundary.
- `SHA256SUMS`: file hashes (excluding the manifest itself).

## Reproduction

Python 3.10 or newer, standard library only:

```sh
python3 compiler.py example.json compiled_example.json
python3 verify.py
```

The code checks finite canonical witnesses, wire corruptions, occupation
cutoffs, exact toy spectral multiplicities, dyadic telescoping, base-four
decoding, rational power floors, and finite illustrations of the FIN and
limsup constructions. It does not test a noncomputable sequence, certify the
input theorem, or constitute a formal proof.

Rebuild the PDF with a standard TeX Live installation:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Scope and limitations

The accepted arithmetic theorem does not give numerical values of all its
fixed constants. The universal polynomial and number of modes are existential;
the generic compiler is executable given a source polynomial. No numerical
universal coefficient list, Lean formalization, independent expert review, or
physical implementation is claimed. The construction uses finitely many
infinite-dimensional bosonic modes and the threshold is a trace-convergence
boundary, not a thermodynamic-limit phase transition. Related classical
results and earlier algorithmic thermodynamics are credited in the paper.
The combined result is a candidate for research novelty, not a certified
priority or a resolved named conjecture. No repository files were modified.

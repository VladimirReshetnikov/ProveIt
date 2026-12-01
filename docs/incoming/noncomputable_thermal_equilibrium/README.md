# Noncomputable thermal equilibrium in a fixed gapped polynomial system

Research note prepared for Vladimir Reshetnikov, November 30, 2026.

## Result

Accepting the single-fold Diophantine theorem in the pinned `openai/math` source, the paper proves the existence of one fixed integer polynomial Hamiltonian on finitely many bosonic modes with:

- Degree at most five in number operators (at most ten in creation/annihilation operators).
- A known unique vacuum ground state and exact spectral gap one.
- Positive commuting interactions supported on at most four modes; every term vanishes on the vacuum.
- Compact resolvent, an explicit polynomial spectral-count bound, and finite Gibbs trace at every positive temperature.
- A partition function and one fixed single-mode equilibrium probability of exact Turing degree 0' at every positive computable inverse temperature.
- Computable, exactly 2-pi-periodic real-time evolution.
- Every positive occupation moment infinite, while all Hamiltonian-energy moments are finite.

The common-architecture extension realizes every computably enumerable Turing degree. Adding any positive harmonic confinement makes equilibrium computable, while its removal has no computable convergence modulus and no positive Hölder rate.

## Read first

- `paper.pdf`: complete proof, source comparison, and interpretation limits.
- `paper.tex` and `sections/*.tex`: full editable LaTeX source.
- `SOURCE_PROVENANCE.json`: pinned commits, exact source paths, and prior-art references.
- `code/README.md`: exact compiler, examples, and reproducible finite checks.
- `VERIFICATION.json`: scope and status of verification.
- `PDF_QA.json`: final rendering, typography, and reference checks.
- `CHECKSUMS.sha256`: integrity hashes for all other files.

## Rebuild the paper

With a standard TeX Live or MiKTeX installation including Latin Modern and the usual AMS packages:

```bash
bash build.sh
```

This runs pdfLaTeX three times to resolve the table of contents and references.
The paper was compiled with pdfTeX 1.40.26, LaTeX2e 2024-11-01, and Latin Modern fonts.
No network access is needed once the LaTeX packages are installed.

## Reproduce the exact code checks

Requires Python 3.10 or newer; no third-party Python packages.

```bash
cd code
python3 validate.py
python3 compile_hamiltonian.py check artifacts/squares_compiled.json
```

To regenerate the JSON outputs, use `python3 validate.py --write-artifacts`.

The validation covers 4,491 occupation assignments, 324 original polynomial assignments, 12 malformed-input and normalization checks, crafted large witnesses, artifact tampering, degree, and locality.
A square-index toy thermal calculation has a rigorously certified interval of width less than 1.501e-10.

## Exact claim boundaries

1. The repository's single-fold theorem is an accepted mathematical input, as requested. It is not re-proved here.
2. The source does not provide numerical coefficients of a universal single-fold polynomial. The theorem therefore supplies an existence result and a fully explicit compiler from a supplied polynomial, not an enumerated universal Hamiltonian or numerical universal mode count.
3. The four supplied examples are decidable and explicitly nonuniversal. The compiler preserves all supplied witnesses and does not decide whether a polynomial is single-fold.
4. The new proof is human-readable and internally reviewed. No Lean, Rocq, or other proof-assistant verification is claimed.
5. Historical priority is not certified. Diophantine Hamiltonians, unique-ground undecidability, and program-space noncomputable partition functions have substantial prior art, discussed precisely in the paper.
6. For one fixed system, noncomputability means failure of arbitrary-precision computation. A single fixed tolerance can always be met by hardcoding some rational approximation.
7. Finite Gibbs trace is compatible here with infinite mean oscillator occupation. No finite-resource hypercomputation or experimental implementation is asserted.

The proof depends on the OpenAI single-fold theorem. The Anthropic and AxiomMath repositories were also surveyed but are not mathematical dependencies of the selected result.

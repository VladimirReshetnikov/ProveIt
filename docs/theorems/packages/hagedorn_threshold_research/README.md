# A second-jump Hagedorn temperature in a fixed polynomial oscillator system

Research package — 1 December 2026

## Main contribution

Relative to the single-fold Diophantine representation theorem in OpenAI family 242 (accepted as requested), one fixed finite-mode integer quintic polynomial template realizes exactly the thermal convergence domains of the following types, in dimensionless inverse-temperature units `t = beta / log(2)`:

- `(0, infinity)`;
- `(a, infinity)` for any finite positive `a` with a Sigma-2 strict upper rational cut;
- `[a, infinity)` for precisely the finite positive left-c.e. `a`;
- the empty set.

All instances have known unique vacuum and first excited state, exact unit gap, full nonnegative integer spectrum, compact resolvent, and uniformly computable energy multiplicities and finite-energy eigenspaces. Each Hamiltonian is a sum of nonnegative commuting interactions of support at most four modes.

In particular, one fixed instance has a critical inverse temperature of Turing degree 0'' even though its entire finite-energy spectrum is computably accessible. Deciding trace finiteness at a fixed rational positive inverse temperature, or whether any positive inverse temperature works, is Sigma-2-complete across the template; deciding finiteness at every positive inverse temperature is Pi-3-complete. All critical cuts and endpoint behaviors survive bounded self-adjoint perturbations. At any fixed computable temperature strictly on the convergent side, the unperturbed Gibbs state is computable (nonuniformly); a positive occupation penalty restores all-temperature convergence and uniform computability.

## Contents

- `paper.tex` — full mathematical manuscript and bibliography.
- `paper.pdf` — compiled paper.
- `code/verify.py` — exact generic residual compiler, finite example checks, and arithmetic for the stream rules.
- `code/example_compiled.json` — generated residual system for the decidable quadratic example.
- `code/verification.json`, `code/verification.txt` — actual recorded results.
- `source_manifest.json` — catalog and literature provenance.
- `proof_audit.md` — dependency and proof-scope review.
- `build.sh`, `requirements.txt`, `SHA256SUMS.txt` — reproduction and integrity.

## Reproduction

Python 3.10 or later with SymPy 1.14 was used for the exact tests. The paper uses standard TeX Live packages.

```sh
python3 -m pip install -r requirements.txt
python3 code/verify.py
sh build.sh
sha256sum -c SHA256SUMS.txt  # run before rebuilding to check delivered bytes
```

The script verifies 4,050 canonical assignments for a quadratic input, 1,000 independently varied occupations, 7,315 finite-box tuples, 24,310 exhaustive tiny-example tuples, 102 exact count comparisons, 325 candidate synchronized events, and endpoint rounding examples. All arithmetic checks use integer/rational arithmetic and symbolic polynomials. The finite example computations are not evidence of undecidability by themselves.

## Status and limitations

The paper proves the implications from the imported theorem; it does not independently prove that source. The source does not specify all numerical constants, so this package does not contain an expanded universal coefficient list or numerical universal mode count. The compiler is executable for a supplied representing polynomial, and the universal stream relations are defined in the paper. The test code checks the local compiler and the stream formulas on decidable toy inputs, not an implementation of a universal Diophantine polynomial or a universal Turing machine. The new proofs are mathematical proofs, not Lean-checked or peer-reviewed. The source catalog, including `web`, was screened, especially the relevant thermal packages; a targeted external literature search is documented in the paper. The exact combination of effective compactness, degree-five normal form, second-jump critical value, endpoint classification, and hierarchy is a candidate new contribution; global novelty and breakthrough status remain unverified. No changes were made to GitHub.

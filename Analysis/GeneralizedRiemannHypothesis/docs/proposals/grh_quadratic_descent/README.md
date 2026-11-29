# A quadratic equation for the unitary descent step in Dirichlet GRH

Read **report.pdf** for the proposed replacement, its proof, the source declarations it affects, and its relationship to previous proposals. **report.tex** is the complete, independently typesettable source. Page 2 states the theorem. Pages 3–5 prove it and apply it to the congruence matching argument. Page 7 gives an example beyond the existing theorem and a shorter implementation option for the finite-family corollary.

The comparison uses ProveIt commit `666230aaf3f280e9ad5ecb6e81fb88de834e47b3`, Lean 4.35.0, and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The main replacement target is `New.exists_isTwistedRoot_of_charpoly_eq` in `Lib/GaloisRep/Hilbert90/UnitaryGroups.lean`.

## Lean certificates

| File in `lean/` | What it proves |
|---|---|
| `QuadraticChart.lean` | The quadratic algebra has a two-element basis. The substitution exchanging its roots is an involution, and the distinguished unit has norm one. It proves the specialization identities in associative target rings. |
| `RootEvaluation.lean` | A homomorphism into a possibly noncommutative star ring respects the adjoint on the image under the generator hypotheses. A unitary correction on the cover then evaluates to the desired identity. |
| `CoverSpecialization.lean` | An integral element has a monic annihilator fixed by coefficient conjugation. The resulting quadratic algebra surjects onto the original monic quotient and maps both generators as prescribed. |
| `RootNormTransport.lean` | Relative norm surjectivity in the quotient gives the inverse and twisted-norm polynomial identities simultaneously at every root. |
| `FixedCoefficients.lean` | A unit represented by a fixed polynomial modulo a fixed monic modulus has an inverse over the fixed coefficient ring. |
| `OrbitPacket.lean` | The finite orbit product is monic, invariant, coprime to the prescribed linear polynomial and divisible by each input. It also proves the conjugate-product assertions for the Hermitian branch. |

From the pinned project's `Analysis/GeneralizedRiemannHypothesis/Lean/grh` directory, with its Lean toolchain and Mathlib dependencies built or cached, run the following command. Replace the example path with the absolute path of the extracted archive.

```sh
lake env sh /path/to/grh_quadratic_descent/lean/replay.sh
```

The script compiles the modules into a temporary directory and replays them using `leanchecker`. The check transcript is in `checks/lean-replay.log`. The paper uses the repository's relative Hilbert 90 and relative norm-surjectivity theorems. The latter is an explicit input to the standalone norm-transport certificate. Installing the complete replacement in the GRH project, rebuilding the downstream targets, and measuring a net source reduction remain implementation work. The 209 physical source lines in the report measure the six existing declarations affected by the construction. The six standalone Lean files total 604 physical lines, including general auxiliary lemmas and independent checks.

## Computational checks and source comparison

From the extracted directory, run the following commands using Python 3 and a checkout of the pinned ProveIt revision. The scripts print to standard output. The matching JSON and TSV files are provided in `checks/`.

```sh
python3 checks/check_quadratic_cover.py
python3 checks/audit_quadratic_cover.py /path/to/ProveIt
python3 checks/catalogue.py /path/to/ProveIt
```

The finite examples include characteristic two, a nonreduced polynomial quotient, a coefficient action moving the input polynomial, mixed matrix roots, nonzero zero divisors, and an example over the field of 25 elements showing the stronger hypothesis range. The source audit includes source ranges, occurrences of the relevant declarations, and import paths from the entry point. The proposal catalogue gives the topics and Git blob IDs of the nine reviewed dossiers. `checks/overlap.txt` records the closest comparisons and the scope of the historical index review.

## Typesetting

A standard TeX Live installation with Latin Modern and the packages declared in the preamble can build the report. From the extracted directory run

```sh
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
```

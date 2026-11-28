# Counting sublattices by their generators and estimating a principal minor by matrix words

Read report.pdf for the two complete mathematical arguments. report.tex is its editable LaTeX source. sources.md gives permanent repository links, line accounting, and the proposal comparison. All line numbers in the report refer to the audit pin unless a later revision is named.

## Reproduction

- Build the report twice with `pdflatex -halt-on-error report.tex`. The source uses standard TeX Live article, Latin Modern, AMS, geometry, microtype, booktabs and hyperref packages.
- Run the dependency-free exact checks with `node checks/verify.js`. Compare stdout with checks/verification.txt.
- From a Lean project with Lean 4.35.0 and mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, run `lake env lean /absolute/path/to/checks/TuplePacking.lean`, and similarly for ResidueRank.lean, ResidueSpanning.lean and CornerWords.lean. Each is a standalone source file. No modification of the proof repository is required.
- The arithmetic files check the discrete span partition, the kernel/cokernel argument that makes the squared-modulus specialization work, and the exact residue-field probability numerator. The matrix file checks the induction on arbitrary products using explicitly stated mixed-norm inequalities. It does not postulate the desired minor estimate.
- The number-field finite-quotient adapter, specialization of the mixed-norm interface to complex matrices, trace-log estimate, and complete source integration remain to be implemented. The main report proves those mathematical steps on paper. No full RH/GRH kernel replay or measured changes in total project size are included.

## Verification results

The four principal declarations elaborated with the standard Lean axioms propext, Classical.choice and Quot.sound. The exact finite checker also enumerates the actual fibers, computes local residue dimensions with torsion, and compares every multiplicity to its finite-field formula. Multiple rational primes occur in the cases with modulus 6 or 12. The exact matrix checker tests 400 Taylor coefficients and all 180 marked-pair coefficient identities for degrees 2 through 21.

The supplied PDF is a reading edition typeset from the same mathematical material. The editable TeX can be built independently.

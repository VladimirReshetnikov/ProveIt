# Dirichlet GRH in intuitionistic primitive recursive arithmetic

Open **report.pdf** for the mathematics and verification status. The study advances the translation at the ProveIt revision `dfb23ca4949d4f8768d5a2db872459e5a5c729ec`. The closed judgment `Prf PRAAx [] RiemannIPRA.GRH` remains open. The checked theorem `packet_from_signed_bounds` has precisely two uniform signed inequalities as premises, with the floor square root certified inside iPRA. The principal outstanding input is a uniform proof of the signed automorphic comparison for the same normalized columns and twists.

## Reading the report

- Sections 2–3 give a primitive recursive threshold for the level-prime windows, construct the CM field and its root discriminant, and replace the class-group norm selection by a finite collision.
- Sections 4–6 bound the normalized CM section, give exact algebraic recurrences for its jets and its torsion translates, and bound their derivative denominators at odd split and inert good primes. The discriminant −7 calculation uses an explicit degree-two endomorphism.
- Sections 7–8 give a quantitative minor selection theorem and construct a common height multiplier from a finite signed local envelope. The hypotheses on the original automorphic data are explicit.
- Sections 9–10 connect one right-half-plane margin to the literal integer inequality and present the checked Lean and scalar proof artifacts.
- Sections 11–12 give the remaining common estimate, its order of quantifiers and the status of all 21 obligation identifiers in the supplied reports.

## Verification

Run these commands from the unpacked directory.

```sh
python3 -B verify.py
python3 -B verify.py --lean
```

The first needs only Python 3.10 or later. The second additionally needs Lean 4.32.0 on PATH. Use `--lean-bin /path/to/lean` for another location. The Lean files use the bundled standard library. The standalone reconstruction and its upstream source correspondences are described in `formal_artifacts/README.md`. The raw proof trees are checked by the upstream scalar checker. The numerical checks illustrate individual arguments and bounds; their finite coverage is independent of the paper proofs.

Compile the manuscript using `latexmk -pdf report.tex` in a TeX Live installation with AMS, Latin Modern, geometry, booktabs, tabularx, xcolor, fancyhdr and hyperref. All TeX inputs are included. The unmodified input archives are in `references/`, together with the identifiers used to cite them in the report. The `evidence/` directory includes both input replay logs, source pins and verification output. `SHA256SUMS` covers all package files other than itself.

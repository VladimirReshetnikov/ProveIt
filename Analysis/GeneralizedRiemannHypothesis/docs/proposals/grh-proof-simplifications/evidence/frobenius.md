# Exact Frobenius-factor weights

Snapshot 42fef19fc350f962f2764d4f969997453437fe61, repository VladimirReshetnikov/ProveIt. All implementation files below are relative to Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/UpperBound/ElementaryDivisors.

## Consumer

* AveragingMap.lean:366 calls degree_le_of_coeff_substitutionOperator.
* AveragingMap.lean:413 calls abs_defect_sub_copyWeight_le. The resulting weight comparison is used for the defect condition and the pairing congruence at lines 477 and 512, combined at line 579. The estimates serve the marked-prime elementary divisors in Theorem A.
* Orientation: Lib/GLn/SchurModule/Basic.lean:432 maps the input variable c to the sum of A(b,c) times output variable b. Line 511 defines the matrix entry indexed by beta, gamma as the beta coefficient of the substituted gamma monomial. Thus beta supplies the left diagonal potential, gamma the right.
* FrobeniusFactors.lean:69–130 gives the Frobenius matrices, row-dependent product length, symmetric-power tensor, and the existing copyWeight convention.
* Keep FrobeniusFactors.lean:408 (identification with actual arithmetic defect), :470 (mod-p identity), :506 and :511 (conjugated factor and identity) and :707 (normalization of defect). Preserve the module's change-of-frame adapters and both final theorem signatures.

## Candidate source footprint

The complete existing declaration regions below, comments and whitespace included, delimit work to review. Numbers are gross historical source regions. Net change requires new Lean code and a build.

| Lines of FrobeniusFactors.lean | Physical lines | Current purpose | Proposed substitute |
|---|---:|---|---|
| 269–390 | 122 | Row bounds in a real filtration for cofactors, reverse products and symmetric powers | Laurent covariance of one generic substitution coefficient |
| 520–702 | 183 | Filtered Frobenius factors, entry weights, step error, two-sided specialization | Corrected exact entry identity; count the marked factors modulo w^c |
| 736–781 | 46 | Deduction of the final defect threshold | Three endpoint bounds and the marked-factor estimate |
| 793–817 | 25 | Degree via a zero-adic filtration | Total degree in independent raw factors |

These ranges identify 376 physical lines for comparison. Three useful definitions begin inside the first part of the file before line 269. Existing universal filtration helpers can stay as optional lemmas if their APIs are to be supported. At this snapshot an identifier search of the other Lean sources found no textual callers for the intermediate declarations in these four intervals. The proof still needs degree counting, the conjugation identity modulo p and the identification with the original defect. In particular, none of RootLemma or the shared Gauss-filtration library is credited as a saving.

## Proposal overlap

The historical primary report edge_hecke_simplification/report.tex at commit 692a43ef4e7941ecea85df9c591ce2532eea1b97, in its opening section, explicitly retains the Frobenius substitution estimates while changing how the invariant linear form is constructed. Its character polynomial and trace construction are excluded from this recommendation. The historical discrete_hecke_simplification replaces a Pieri-cone volume and Smith-direction bounds. grh_frobenius_jet_simplification handles inert elliptic theta jets, and grh_frobenius_prefix_review handles Frobenius descent for Selmer congruences. A scan of current proposal TeX, prose and tabular inventories for FrobeniusFactors, abs_defect_sub_copyWeight, substitutionOperator and Gauss filtration yielded no positive matches. This is a comparison with the available repository and report inventory.

## Independent checks

Run python3 checks/frobenius_checks.py (Python and SymPy). All 45,792 exact rational single-edge identities passed. The small system used an even letter, an odd letter with adjugate transpose, integer conjugation by a unipotent triangular matrix, and P=2. It satisfied the stronger corrected-weight estimate for 128 nonzero coefficient/choice-of-distinguished-copy tests using the actual 2-adic valuations. This second test precedes the numerical size hypothesis. Separately 4,998 admissible choices of the size parameters passed the conversion back to 3kc. These experiments check conventions and small examples. The replacement is a paper proof.

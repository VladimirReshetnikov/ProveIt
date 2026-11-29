# Final comparison for the three selected mechanisms

Pinned source and current proposal corpus: `9f4baafefb9e7b63eddc520f55747daf0ed20623`.

This note distinguishes source-specific additions from previously proposed mathematics. It supplements `current_proposals.json` (13 current packages and their primary files) and `historical_secondary_exclusions.tsv` (a conservatively retained 56-label historical inventory). Historical labels are not a count of 56 independent mathematical ideas, and some directory names were reused for unrelated mechanisms. Full independent verification of the historical corpus is not claimed.

## 1. Finite Schur reconstruction for theta norm balls

**New application under consideration.** Use finite Heisenberg/Schur rank-one reconstruction to show an invariant nonarchimedean theta norm is proportional to a finite maximum of evaluations. A maximal determinant minor supplies an exact Gauss basis for that finite evaluation norm. For the source ball of radius equal to the norm of a nonzero theta section, obtain a free finite lattice and its full-rank reduction without first assuming a finite module surjects onto the ball. This targets `Lib/Shimura/ThetaNormality/NormalGeneration.lean` and its geometric consumers.

**Closest prior work that must be acknowledged.** The historical package `grh-green-socle-simplifications` already contains a section titled “A finite test for integral elliptic theta sections.” Its primary `cm/cm-section.tex` was read in full for this audit. It proves

    max(||A||_Gauss, ||B||_Gauss) = max_i |A(x_i) + y_i B(x_i)|

on `Y²+cXY=X³+X`, for `m+1` integral sample points with distinct residual abscissas and the appropriate pole-degree bounds. It divides by a largest coefficient, takes the quadratic Weierstrass norm, and uses a degree/root count over the residue field. An optimal `m`-sample variant uses the elliptic divisor-class criterion. Its source application is `Lib/CM/Integrality/IntegralSections.lean`, not general theta normality.

Primary link: https://github.com/VladimirReshetnikov/ProveIt/blob/9728890ff07679e97537b5c8ff90a9c948f867b7/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-green-socle-simplifications/cm/cm-section.tex

Therefore “finite sampling detects theta integrality” is occupied territory and should not be presented as the new principle. The additional mechanism is the finite Schur reconstruction of an arbitrary invariant theta norm, followed by an exact finite Gauss-basis argument at the higher-dimensional ThetaNormality interface. The old elliptic interpolation proposal does not supply this representation-theoretic identity or replace the finite-flat/Nakayama assumptions at that interface.

**Other nearby historical work.**

- `grh-fourier-frames` constructs a short frame of elements of a cyclotomic-quadratic number-field lattice with frame bound coprime to the conductor, to serve the arithmetic integral vacuum. It does not construct a finite-evaluation Gauss basis for a theta norm ball. Primary report targeted sections read directly: https://github.com/VladimirReshetnikov/ProveIt/blob/6e1b236f34f7840c014fac93343746acfa69223b/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-fourier-frames/fourier-frames.tex
- Historical `grh_simplifications/sections/arithmetic.tex` proves the cyclicity and determinant-discrepancy bound of a DVR intertwiner module when the source representation spans all matrices. The elementary full-matrix commutant argument is prior work, but its consumer is a conjugate-dual Hom module, not theta norm determination.
- `grh_dual_fitting` uses matrix units to pack independent rows into representation-valued relation blocks and recover a Fitting determinant length. Matrix units and Morita-style row packing are prior work. They do not supply the arbitrary invariant norm or maximal-minor sampling argument.
- `grh-signed-flag-extrema` uses a minimum determinant valuation among the original maximal minors to attain a Selmer length bound at a specialization. Its maximal-minor argument is over a DVR and concerns relation kernels. It does not establish an exact Gauss basis of a finite-sampling norm over a possibly nondiscrete valuation ring. Primary report's Selmer and CM sections read directly: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-signed-flag-extrema/grh-shorter/report.tex

**Necessary statement precision.** The source `normBall f` uses the attained radius `thetaNorm f`. If a norm is `C` times a finite Gauss norm and `C` is outside the field's value group, an arbitrary real-radius ball can define a nonprincipal valuation cut. Do not claim every arbitrary real-radius ball is finite free. The source attained-radius balls are the intended application.

## 2. Prefix-head weights via existing height moments

**New application under consideration.** In the late `sum_globalWeight_le` theorem of `New/Spanning/MainTerm/GlobalSieve.lean`, inject heads into their tuple of prefix products, majorize each coordinate weight by a scalar times `H(δ)^(-3)`, enlarge to a Cartesian product, and factor the finite sum. This changes the final head-weight consumer from “maximum weight times number of possible heads” to a product of scalar height moments.

**Prior work to reuse.** The historical `grh-fourier-frames` report already gives a two-chart height-separation bound and an inverse-cubic height moment at most `54^f`. It specifically replaces the denominator-ideal counting proof in `Frequencies.lean` and points to the early frequency-sum consumer in `GlobalSieve.lean`. The current source already has `sum_height_inv_cube_le` with a sufficient constant.

Thus neither the scalar height-moment theorem nor its proof is new here, and its source lines must not be counted as new savings. The new step is a second application of that existing result to prefix-head weights. No matching prefix factorization was found in the primary Fourier report or the reviewed current proposals. This is a modest appendix, not the main shortening. It is unrelated to the old Bessel/Krylov finite Fourier moments or the principal-minor matrix-word estimates.

## 3. Direct finite-idele CM splitting-character symbol

**New application.** Replace the full-idele norm-kernel construction in `CMSplittingCharacters.lean` by the explicit formula

    υ(i_f(j(b))) = η_f(b)

for every finite idele `b` of the maximal real subfield. Here `j` is finite-idele base change, `i_f` adjoins infinite components 1, and `η_f` is the quadratic Artin sign. The proof uses the existing sign-refined finite norm decomposition and principal-idele phase formula. It recovers the exact original `-1` value at self-conjugate finite uniformizers while removing the unconsumed full norm-membership character and square-root assembly.

No corresponding proposal was found in the 13 current packages or the retained historical mechanism inventory. The existing CM period, CM norm-balanced theta product, CM homothety and cyclotomic integral-field-presentation proposals serve different consumers and do not give this character-restriction calculation.

Full mathematical proof and integration boundaries: `cft_direct_symbol.md` and `cft_direct_symbol.tex`. Reproducible pinned lexical audit: `audit_cft.py`, with output `cft_source_audit.json`. The gross surface is 219 physical / 175 nonblank code lines; the new formula and adapters still need to be subtracted. Nine removed declarations have no external code references among the 809 source files. The shared finite norm helpers remain in place.

## Rejected overlaps and checks

We did not propose another adaptive cutoff, finite Taylor jet, quadratic-twist selector, direct ramified spanning recurrence, weighted-cover gauge clipping, CM norm-balanced product, primitive-torsion tangent/Frobenius bound, row-Morita Fitting proof, supplied-neighbour-unitary shortcut, or finite Weil vacuum column. Those are already occupied.

We also examined point-class/Lefschetz trace abstraction, consumer-specific Kisin comparison, and generic Wedderburn/character-theory replacements. No concrete additional deletion with discharged replacement obligations was established, so those are not recommended as results.

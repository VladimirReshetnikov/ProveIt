# Proposal audit refresh through 8a46c237

## Conclusion

**The proposed direct scalar-convolution replacement of the Bessel Schur bound
remains distinct from all proposals inspected through commit
`8a46c237166c8473d6dfac37fe998cd14fe3ff5e`.** The two newly added packages contain
five groups of mechanisms, described below. None proposes the scalar
autocorrelation/adjoint-energy argument, the exact quotient norm transfer, or
removal of the `Orbit` section in `Lib/DiscreteSeries/Bessel/SchurBound.lean`.
Their analytic measure proposals act on different theorems and preserve the
Schur-bound contract that this review simplifies.

The source target and its direct consumer are byte-identical between the two
reviewed commits. Thus the old 257-line gross scope remains applicable to those
files at the refresh commit. This does not assert that the whole source tree is
unchanged or that the 257 lines are a net implementation saving.

## Exact revisions and census

Baseline: `f05a07be3bda29ddd100931fdb4bb28aeeaaa52b`.

Refresh: `8a46c237166c8473d6dfac37fe998cd14fe3ff5e`.

The baseline had **22 proposal directories and 373 files**. The refresh has
**15 proposal directories and 285 files**. There are **two new packages with 51
files**, including 49 non-PDF files. The 12 directories present under the same
name at both revisions have identical Git tree objects. No such package has
modified content. The characteristic-polynomial-filter package is an additional
byte-identical rename. Consequently the content refresh consists precisely of
the two new packages; the other changes are retirement and renaming.

The review therefore covers the original 22 package histories plus the two new
ones, retaining all historical exclusions. Counting the rename as another novel
proposal would be incorrect.

| Change | Directory |
|---|---|
| Added | `grh_green_character_simplification` |
| Added | `grh-trace-lattice-simplifications` |
| Byte-identical rename | `grh_simplification` → `grh-characteristic-polynomial-filters` |
| Retired, still excluded | `cm_norm_theta_simplification` |
| Retired, still excluded | `cyclotomic-interpolation-and-theta-lifts` |
| Retired, still excluded | `grh-direct-period-groups` |
| Retired, still excluded | `grh_archimedean_simplification` |
| Retired, still excluded | `grh_finite_grids` |
| Retired, still excluded | `grh_frobenius_jet_simplification` |
| Retired, still excluded | `grh_order_tests_2026-11-27` |
| Retired, still excluded | `newton_torsion_simplification` |
| Retired, still excluded | `orbital_theta_exchange` |

Retirement is not evidence that an idea has become available to propose again.
The full baseline taxonomy and its older recorded exclusions continue to apply.

## New package: Green characters, ramified boxes, and a Bessel commutator

The complete report, both included sections, readme, implementation-boundary
notes and follow-up audit were read. The supplied component declarations and
focused searches of all non-PDF files were also inspected for any additional
mechanism. The package has three independent mathematical directions.

1. **Green character theory by stable-subspace counts.** Evaluate homogeneous
   Hall products at the identity by counting flags, yielding the exact label
   degree `A_n / ∏(q^{d_P}−1)`. Compute the Green class function through a product
   over the simple types of the socle; square-zero marks extract its first
   derivative. A graph-lift count gives cuspidality and the block-average
   interface. Summing primary semisimple conjugacy classes gives the finite-torus
   inner product. Targets are `Lib/LocalGL/Green/TauFunctions.lean` and
   `CuspidalFunctions.lean`; the general Mackey theorem is retained. The report
   explicitly permits retaining general primary-support and complement lemmas.
2. **Ramified source by a free finite action and box differences.** Identify the
   free action of `(Z/(N−1))^f` on source double cosets. Arrays with zero sums
   along every axis are identified integrally with their interior values. This
   gives the exact source dimension ratio `((N−2)/(N−1))^f` and short generators
   without the old factor `4^f`, by disjoint support within each box. The source
   target is `New/UpperBound/Size/ShortColumns.lean`, before the Poincaré map;
   higher-stage single-generator interfaces remain.
3. **Bessel Haar conjugation invariance by an explicit commutator.** On each
   Heisenberg floor the diagonal dilation gives
   `[D,n(v,t/3)] = n(v,t)`. Every abelian character of the relevant normalizer
   therefore kills the unipotent Bessel group; compact invariance handles the
   middle unitary factor. Apply this to the Haar multiplier. The target is
   `Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`, replacing a contracting
   dilation/norm-supremum argument, and using existing floor factorizations.

The third direction is the closest in vocabulary and source neighborhood. Its
conclusion is invariance of a Haar measure under conjugation. It does not prove
a convolution norm inequality, use a minimal idempotent's scalar correlation,
or remove a Hilbert orbit family. It can be implemented independently of the
present Schur-bound replacement.

Pinned sources:

- [Green report](https://github.com/VladimirReshetnikov/ProveIt/blob/8a46c237166c8473d6dfac37fe998cd14fe3ff5e/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_green_character_simplification/report.tex)
- [Ramified source section](https://github.com/VladimirReshetnikov/ProveIt/blob/8a46c237166c8473d6dfac37fe998cd14fe3ff5e/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_green_character_simplification/parts/ramified.tex)
- [Bessel commutator section](https://github.com/VladimirReshetnikov/ProveIt/blob/8a46c237166c8473d6dfac37fe998cd14fe3ff5e/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_green_character_simplification/parts/bessel.tex)

## New package: trace lattices and compact Haar mass

The complete report and all four included TeX sections, readme, revision audit
and component declarations were inspected. There are two mathematical
directions, with optional quantitative refinements inside the first.

1. **Trace-lattice proof of the Siegel witness and subspace-height sum.** Calibrate
   the adelic discriminant as a Euclidean trace-lattice covolume. Use the integral
   dual and complementary sections to recover exact equality of complementary
   heights. A single adapted rectangular box gives a product bound for real
   successive minima; block the minima into complex-field-independent vectors
   to produce the actual integral witness. Pack at the improved separation
   scale `√f`, then use `T ↦ T⊥` to replace corank `s` by
   `h=min(s,k−s)`. The stated estimate becomes
   `(25hR)^{f(k+1)h}`. An additional permutation/root-of-unity orbit count divides
   by `h! w_E^h`. This replaces the sum over rational spans in
   `New/Spanning/RemainingTerms/SiegelLemma.lean`; it composes with the already
   proposed finite-index row count, which is a separate factor.
2. **Compact unitary Haar normalization in the defining Cayley chart.** Evaluate
   the Hermitian matrix integral
   `J_n = ∫ |det(I+iH)|^(−2n) dH` using the classical Hua–Pickrell formula or a
   direct last-row/last-column recurrence. The block substitution separates a
   real scalar beta integral and a complex radial integral. It gives the exact
   probability normalization, replacing the compact norm/polar-density
   comparison in `Lib/DiscreteSeries/Haar/TotalMass.lean`. The indefinite-group
   polar formula and radial laws with other callers remain.

The second direction uses nonnegative integrals and Fubini/Tonelli, as many
analytic proofs do, but has a different mathematical contract. It determines
an absolute Haar normalization. The Schur proposal proves a sharp convolution
bound relative to an already specified Haar measure and its value `d=e(1)`.
Neither calculation subsumes the other.

Pinned sources:

- [Trace-lattice proof](https://github.com/VladimirReshetnikov/ProveIt/blob/8a46c237166c8473d6dfac37fe998cd14fe3ff5e/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-trace-lattice-simplifications/lattices.tex)
- [Lattice implementation and compatibility](https://github.com/VladimirReshetnikov/ProveIt/blob/8a46c237166c8473d6dfac37fe998cd14fe3ff5e/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-trace-lattice-simplifications/lattice-port.tex)
- [Cayley Haar normalization](https://github.com/VladimirReshetnikov/ProveIt/blob/8a46c237166c8473d6dfac37fe998cd14fe3ff5e/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-trace-lattice-simplifications/cayley.tex)

## Target identity across revisions

| File under `Lean/grh/src` | Git blob at both revisions |
|---|---|
| `Lib/DiscreteSeries/Bessel/SchurBound.lean` | `bb0fd13cdf3afc0a9c4ca1e1e4691de760a8ad39` |
| `New/Spanning/Bessel/SchurBound.lean` | `8a82cd08e213dd8f2b223a783540f244a643207b` |
| `Lib/General/Measure/IdempotentKernel.lean` | `83a88d0c7bc58c546c3c52716faa6ee357a3114e` |
| `Lib/DiscreteSeries/Bessel/Basic.lean` | `435d25e2fc281839f52937bc143372639596b23a` |

The baseline checkout was not changed. `git diff`, `git ls-tree`, `git show` and
`git cat-file` read the refresh directly from the object database. The manifest
`proposal_refresh_8a46c237_manifest.json` records all baseline/current directory
tree IDs, the complete 285-file refreshed inventory, the 51 added files with
blob IDs and SHA-256 hashes, the nine retirements, the exact rename, and the
four source comparisons above.

## Recommended report update

Keep the original source snapshot for the detailed line audit. Replace any
unqualified statement that there are “22 current proposal directories” with:

> The exclusion audit covered all 22 proposal directories at the source
> snapshot, then checked the two new packages and all intervening proposal
> changes through `8a46c237166c8473d6dfac37fe998cd14fe3ff5e`, where 15 directories
> remain. Retired proposals remain excluded, and the renamed filter package is
> byte-identical. No overlap with the proposed Schur-bound replacement was
> found.

This is a source-specific nonduplication conclusion for the inspected revisions,
not a claim of originality for the underlying harmonic-analysis theorem.

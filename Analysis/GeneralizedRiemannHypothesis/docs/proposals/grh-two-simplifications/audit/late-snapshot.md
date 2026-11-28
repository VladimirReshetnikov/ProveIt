# Later public revision checked on 28 November 2026

At approximately 20:35 UTC GitHub identified `14a6a5c3bfcba64efa6957ab9b6b3abe73ecfc64` as the most recent commit in the repository search and returned the same comparison for that revision and for `main`. The newer commit is dated 20:33:32 UTC. It is eleven commits ahead of the report's reference `9728890ff07679e97537b5c8ff90a9c948f867b7`. The compare API returned 142 changed paths. The report's source line references use the original immutable revision. [Full comparison](https://github.com/VladimirReshetnikov/ProveIt/compare/9728890ff07679e97537b5c8ff90a9c948f867b7...14a6a5c3bfcba64efa6957ab9b6b3abe73ecfc64)

## Changes to the proposals

The later directory has 12 proposals, confirmed by listing Git tree `66f6a46ade854efacead87e7b08e3fb22d54bf96`. Its Lean project tree is `d2cffc91b436c878e83da7fed8cd0a11589f2d0c`. Eleven are identical to directories at the reference revision. The repository removed `bessel_dual_completion` and `grh-green-socle-simplifications` and added `grh_quadric_density`. The union of both inventories comprises fourteen proposal directories. The earlier inventory retains the two retired proposals as prior work. [Later directory](https://github.com/VladimirReshetnikov/ProveIt/tree/14a6a5c3bfcba64efa6957ab9b6b3abe73ecfc64/Analysis/GeneralizedRiemannHypothesis/docs/proposals)

The added paper splits a Hermitian norm into hyperbolic pairs over a compact open ring. Conditional on one coordinate of each pair, the remaining map pushes Haar probability to Haar probability on the content ideal. The mean index of the ideal bounds the density on the fibres. The paper applies this to `New.Floors.IntegralPlace.exists_kernel_isDisintegration_le` and calculates some even-rank densities exactly. Its integration and novelty section concerns the local one-vector disintegration. The Bessel proposal here estimates a finite group's conjugacy mean from a Fourier transform on the matrix algebra. The genus proposal here distinguishes global unitary double cosets by a finite quotient at fixed Gram matrix. The three arguments have different inputs, outputs and Lean consumers. The added paper's readme and source have Git blob IDs `d9b3ec98930cb1d46bf50a38e1be2b66ca804a13` and `608e3628f1eaef3213375c597c063bada26eb2b7` respectively. [Added paper](https://github.com/VladimirReshetnikov/ProveIt/blob/14a6a5c3bfcba64efa6957ab9b6b3abe73ecfc64/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_quadric_density/quadric_density.tex)

## Targeted source identities

The seven changed Lean source files in the full comparison were Eigenvalues, TauFunctions, StationaryPosition, FillingData, LargeFunction, LatticesOfCorank and SiegelLemma. The guide was expanded and reorganized, and now includes a chapter concordance. For seventeen modules used in the report, the Git blob returned directly by GitHub at the later revision matches the earlier source bytes by the Git blob hash algorithm. Paths in the table are relative to `Lean/grh/src`.

| File | Shared Git blob |
|---|---|
| `New/Spanning/Unfolding/Moments.lean` | `806bd28f65cdfe426004e23a0e8ba1294def32c0` |
| `New/Spanning/Unfolding/ReducedGroups.lean` | `902faa8ac0446e72ee82ba045404199718184d37` |
| `New/Spanning/Unfolding/Climbing.lean` | `57ca6c3792f03fd628cc200b948bfbc84504af95` |
| `New/Spanning/Unfolding/BesselLevelStructure.lean` | `ab99374c5683ad7d416dd4baa6f52230f7047e18` |
| `New/Spanning/Unfolding/Setup.lean` | `a54f7bb24f51e51913d3d164edf1ccd5656719a1` |
| `New/Spanning/Bessel/Basic.lean` | `c8f7ad011bbcbfd087b5e6c095e9bfbfc71079e9` |
| `Lib/DiscreteSeries/Bruhat/FloorGroups.lean` | `a5e9f316d5195e2cf0448b371d8c596409f8ebd9` |
| `Lib/General/Groups/BesselGroups.lean` | `74f8b359e84611a41fdd5902506e22ef843fe344` |
| `New/UpperBound/Size/ClassCount.lean` | `5c9a4beba811d689c4bf3d61bdf6f08139b2730a` |
| `New/UpperBound/Size/Estimates.lean` | `bbfddcc3eb61f075241aa7f94dc231f736cc2d61` |
| `Lib/Adelic/Reduction/FirstMinimumShortBases.lean` | `2e37e2d331ba290c58e77edc98a10fe4e557d106` |
| `Lib/Adelic/Adeles/IdeleModulus.lean` | `0270c3a68fd61098bbd77bd26198d9872de1919c` |
| `Lib/General/Measure/HaarModulus.lean` | `eaab0b8fa124c3dc7b8964763f635f16d3e11882` |
| `Lib/General/LinearAlgebra/MinorProducts.lean` | `d401a6cc91cf032191f2a022f038fe4f4a886f54` |
| `Lib/General/NumberTheory/SUnitsAndClassNumber.lean` | `d443a2d8a58bcc812b6c28ce99a2484ff9479138` |
| `New/Spanning/Frames/FixedLines.lean` | `1e48e82aafbe528ac5e7913d5934fa7b830152e6` |
| `New/Spanning/MainTerm/FiniteSieveSystem.lean` | `c297003676ed56e6519f9716694160c68ffc79c3` |

These comparisons identify the statements, source regions and proposal texts under review. They leave open the engineering measurements that require an integrated Lean port.


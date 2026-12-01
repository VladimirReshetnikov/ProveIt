# Formalization map — future work, not a completed Lean proof

The archive contains a complete human-readable proof relative to its stated
mathematical inputs. It does not contain a checked formal proof of the new
theorem. This file is a dependency map for a possible later development.

## 1. Existing source interface

The source repository's `lean/docs/354.md` describes its cubic-torus
formalization. The comparator interface is
`lean/ComparatorChallenges/CubicTorus.lean`, with the specification name
`OAI.CubicTorus.unit_cubic_isoperimetric`.

That file defines the unit torus, volume, finite perimeter, canonical balls,
tubes and slabs, congruence up to isometry and null sets, and the complete
minimizer classification. A comparator specification is not by itself the
implementation of its proof. This work did not rebuild the repository's
Lake project or independently check its acceptance configuration.

The new development would have to import the actual proved source theorem
through the source project's verified interface, not introduce a new axiom
with a similar name or conceal a `sorry`.

## 2. Proposed mathematical modules

| Module | Content | Status here |
| --- | --- | --- |
| `PeriodicCoulomb` | Mean-zero inverse Laplacian, Green/Fourier energy, L1 continuity, energy bound | Analytic proof supplied |
| `StableModels` | Jacobi spectra and volume/translation complement for sphere, cylinder, slab | Explicit proof supplied |
| `StableBranch` | Pulled-back W2,p Poisson inverse, augmented IFT, elimination of translation residuals | Detailed proof supplied; substantial formal analysis needed |
| `GlobalExhaustion` | BV compactness plus uniform quantitative local minimality forces a global minimizer onto a nearby branch | Short abstract proof supplied |
| `Coexistence` | Smooth transverse crossing, branch ordering, slope formula | Detailed proof supplied; scalar part comparatively accessible |
| `RobinEnergies` | Harmonic mean-value reductions and exact three model energies | Complete derivations supplied |
| `CertifiedConstants` | Rational intervals, Machin formula, finite-series and lattice/product tails | Executable exact arithmetic supplied; kernel formalization still needed |
| `ShapeRelaxation` | Nonconstant boundary potential, first shape derivative, quadratic energy decrease | Complete proof supplied |
| `TieSelection` | Strict-BV first-variation continuity and variable-volume first-order selection | Self-contained proof supplied |

## 3. Abstract global exhaustion statement

Useful abstract data are a compactness theory for regions, a continuous
volume map, a lower-semicontinuous perimeter, a continuous bounded
perturbation, a complete list of limiting minimizer orbits, and uniformly
quadratically isolated nearby critical branches.

The core argument has only four steps:

1. A contrary sequence of extra global minimizers has a limiting
   unperturbed minimizer.
2. The source classification identifies its orbit.
3. The matching critical branch at the same volume converges to that orbit.
4. The uniform local inequality and global minimality force zero distance
   between the minimizer and the matching branch.

This lemma can be formalized separately from the PDE machinery that
constructs the branches and proves their local inequality.

## 4. Arithmetic certificate strategy

The integer program can be translated to rational interval objects with
proved inclusion lemmas for addition, multiplication, inverse, square root,
and conversion to decimal bounds. Each transcendental enclosure has an
explicit finite-series identity and remainder theorem in the paper.

The lattice cutoff enumerates exactly the integer triples with infinity
norm at most four. Grouping by squared norm is a finite counting operation.
The remaining tail is a positive geometric majorant. The final sign
claims can then reduce to exact integer comparisons after all analytic
enclosure lemmas have been established.

The output JSON by itself is not a formal certificate that a proof assistant
has checked; the executable program and all bounding arguments are supplied
so that a later checker can be built transparently.


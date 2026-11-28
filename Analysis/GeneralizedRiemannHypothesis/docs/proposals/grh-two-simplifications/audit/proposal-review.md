# Comparison with the proposal archive

This inventory uses all thirteen immediate directories of `docs/proposals` at ProveIt commit `9728890ff07679e97537b5c8ff90a9c948f867b7`. Its proposals tree object is `8957cfe31d6975480cd23e23e4450e37f9e7994c`. Each row names the directory verbatim and gives the first eight hex digits of its tree object. The examination covered the descriptions, mathematical targets and the sections closest to the two suggested changes. [Pinned directory](https://github.com/VladimirReshetnikov/ProveIt/tree/9728890ff07679e97537b5c8ff90a9c948f867b7/Analysis/GeneralizedRiemannHypothesis/docs/proposals)

| Directory | Tree | Subject and comparison |
|---|---|---|
| `bessel_dual_completion` | `f02c1dda` | Constructs controlled hyperbolic duals of a stationary frame over the reals and differentiates the Gram section there. Its flags enter a real conjugator and an operator norm estimate. The present flags parametrize the fibres of a finite-field character transform. |
| `grh-characteristic-polynomial-filters` | `644a700f` | Uses polynomial cofactors and a cyclic-trace identity for twisted eigensystem transfer and finite-word certificates, with a separate Abel bound. The matrix variable in the present Fourier calculation ranges over every residue endomorphism. |
| `grh-green-socle-simplifications` | `b718e17d` | Computes Green class functions from primary socles and degrees from flags. Also treats the short ramified source and integral CM sections. Its Green degree controls the bad-type projector's identity coefficient. Our finite moment subsequently tests a projector with a given coefficient against the averaged unipotent character. |
| `grh-parahoric-fock` | `023be990` | Computes a parahoric Hecke product via a return probability on projective space and approximates Fock vectors by circle averages. Our probability comes from revealing the images of a Krylov chain under a uniform endomorphism. |
| `grh-trace-lattice-simplifications` | `e84b7d64` | Uses covolumes, successive minima and complementary sections to count off-diagonal theta contributions, and evaluates a compact-unitary Cayley-chart mass. Its trace lattices count small subspaces. The genus proposal encodes a definite unitary double coset by inverse-frame residues at fixed Gram matrix. |
| `grh_adaptive_far_cutoff` | `3bf9b49e` | Chooses a remote prime-remainder cutoff by Gamma averaging and local holomorphy. |
| `grh_direct_convolution_2026-11-28` | `7aaacce5` | Uses scalar adjoint energy and quotient integration for an analytic Bessel Schur bound with its formal-degree constant. The present character is a function on finite general linear groups and the norm sum is over the residue group. |
| `grh_finite_jet` | `ca77441a` | Uses finitely many real Laplace samples and a fixed-order Taylor jet for the distant cutoff. |
| `grh_green_character_simplification` | `4dfa0159` | Counts stable subspaces and flags to obtain Green character degrees and cuspidality, and also gives short ramified forms and a commutator proof of Bessel measure invariance. Our condition on a flag fixes the maps between successive graded pieces of an endomorphism. A stable flag has zero maps to the successive pieces. |
| `grh_simplifications` | `af802af3` | Uses a determinant discrepancy to control a finite congruence-Hom module in Frobenius assembly, with a separate Abel estimate. The genus proposal uses the determinant index of a Gram lattice to count the points of a fixed-Gram fibre. |
| `proof_simplifications` | `01d570a1` | Gives good-prime selection, a remote smoothed Perron estimate, and an improved spanning inequality from orbit moments. That last argument consumes estimates on Poincaré maps downstream from the residue-group character estimate considered here. |
| `shorter-theta-lift-proof` | `366538af` | Uses short character sums or a quadratic large sieve for selecting twists and a direct spanning argument for ramified forms. Its Gram estimates concern translates of a representation after obtaining local moment estimates. |
| `signed_theta_gain_simplification` | `1db0cd8c` | Separates local divisibility losses from colength costs and uses a signed determinant comparison in the arithmetic assembly. |

## The nearest historical and published precedents

The archived stationary-position and direct-period proposals do use iterates of an operator applied to a vector. They construct *one* stationary real flag, control its forms and lengths, and evaluate period integrals at the real place. In the finite calculation, each endomorphism $A$ contributes a varying count of *all* vectors $v$ for which $v,Av,\ldots,A^{2h}v$ are independent. The count gives the entire Fourier transform of the extended Bessel character and hence its norm. The fixed-Gram residue code also differs from the historical residue-row count of prescribed-corank sublattices, which estimates the distinct sublattices by an ideal-zeta sum. The historical comparisons are documented in the previously archived reports. [Stationary and direct-period discussion](https://github.com/VladimirReshetnikov/ProveIt/blob/9728890ff07679e97537b5c8ff90a9c948f867b7/Analysis/GeneralizedRiemannHypothesis/docs/proposals/bessel_dual_completion/stationary_frames.tex#L46) · [Historical inventory](https://github.com/VladimirReshetnikov/ProveIt/blob/9728890ff07679e97537b5c8ff90a9c948f867b7/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_finite_jet/notes/proposal_history_review.md#L91) · [Prior lattice count](https://github.com/VladimirReshetnikov/ProveIt/blob/9728890ff07679e97537b5c8ff90a9c948f867b7/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-trace-lattice-simplifications/lattice-port.tex#L7)

Finite Fourier transformation of an induced unipotent character has a classical precedent. Jay Taylor, *Generalized Gelfand–Graev representations in small characteristics*, Nagoya Mathematical Journal **224** (2016), §6.10 and the proof of Proposition 6.11, applies finite additive-character orthogonality to express the transform as a count of conjugates in an affine slice. Taylor credits George Lusztig's 1992 Proposition 2.5. The report uses the specialization to the two equal arms of the Bessel character, identifies its slice count with a multiple of a Krylov-vector count, and applies it to the named Lean consumer. The comparison is with the supplied project proposals. Priority for the general method or for the hook identity across the research literature would require a separate literature study. [Taylor, journal article](https://www.cambridge.org/core/journals/nagoya-mathematical-journal/article/generalized-gelfandgraev-representations-in-small-characteristics/30CF82303FBF8837A0535A2A93074C71)

## Dates, credits and coverage

The reviewed commit has Git author Vladimir Reshetnikov and timestamp 2026-11-28 12:17:54 −08:00. A directory's tree hash identifies its exact bytes. The commit's author and date identify the repository action. Attribution of the mathematical proof follows the guide, which credits Levent Alpöge with Claude and separately credits the readable formalization and other expository work. The Sutherland checking record linked by the guide names a specific upstream revision. The current comparisons concern the named snapshot and the earlier mechanisms cited above. [Pinned commit](https://github.com/VladimirReshetnikov/ProveIt/commit/9728890ff07679e97537b5c8ff90a9c948f867b7) · [Guide attribution and check record](https://github.com/VladimirReshetnikov/ProveIt/blob/9728890ff07679e97537b5c8ff90a9c948f867b7/Analysis/GeneralizedRiemannHypothesis/docs/guide/README.md#L38)

To reproduce the census in a matching checkout, run

```sh
git ls-tree 9728890ff07679e97537b5c8ff90a9c948f867b7:Analysis/GeneralizedRiemannHypothesis/docs/proposals
```

The numerical check can be rerun from this archive's root with Python 3 and NumPy. The recorded run used Python 3.12.14 and NumPy 2.3.5.

```sh
python3 checks/check_krylov.py
```

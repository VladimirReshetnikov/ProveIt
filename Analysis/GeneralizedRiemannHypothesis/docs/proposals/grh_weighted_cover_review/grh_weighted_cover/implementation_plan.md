# Integration plan for the weighted-cover proposal

Target: `VladimirReshetnikov/ProveIt` at
`42fef19fc350f962f2764d4f969997453437fe61`.
All source paths below are relative to
`Analysis/GeneralizedRiemannHypothesis/Lean/grh/src`.

This is an implementation specification, not an applied or compiled Lean patch.
The mathematical proof and all constants are in the report.

## 1. Introduce the replacement common theorem

Keep `PlaceData.shellNormalization` initially. In `New/Spanning/Frames/Shells.lean`,
replace the `Gauge.IsShell` layer with two results:

* A one-piece estimate, for `S` inside one auxiliary gauge of loss at most
  `Gamma.loss * H^2`, giving `H^(-kappa)` times the common bound.
* A weighted-cover estimate for a countable index type, a support cover, and
  `sum_i H_i^(-kappa) <= Z`.

Use exactly the current hypotheses on the cut Bessel function, the two heads,
the Haar measure, `FloorMassLe`, and the external pointwise gain. Keep `kappa`
natural and allow `kappa = 0`. Require positive finite heights. Do not require
measurability or disjointness of the covering sets, finiteness of the integrand,
or finiteness of the normalization; the current lower-integral APIs suffice.

Set `tau^(400*n^2) = Gamma.loss^(1200*n^2) / H`, and
`g = min (min 1 e) tau`. Apply the existing
`Gauge.formMajorant_sq_le` with its parameter `tau^2`, and the existing
`Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq` with gain `V*g^s`.
The exponent cost is `400*n^2*(50000*n^2+kappa)`, within the existing margin.

Do not add a new near/far split: the conditional deep-vector argument in
`Gauge.formMajorant_sq_le` already includes the case `tau >= 1`.

## 2. Adapt finite places

Retain `idealShell`, its denominator-ideal existence theorem, the generator
theorem, the per-ideal deep-vector theorem, and the per-ideal auxiliary gauge.

Index by `{J : Ideal P.integers // J.cardQuot != 0}` and take `H=J.cardQuot`,
`kappa=m`. Derive countability from the finite sum of strictly positive weights
using the argument already present in `Lib/SiegelWeil/Mass.lean`.
`idealZeta_le_two` gives the sum bound. The finite depth threshold has exponent
`990*n^2`, so the common `1200*n^2` hypothesis implies it.

Preserve the statement and initially the name of `lintegral_shells_le`.
The same `V=2^(1287*n)` and normalization bound imply its existing
`Gamma.loss^(10^9*n^4)` conclusion. Delete finite `dyadicShell`,
`two_pow_clog_le_two_mul`, and `isShell_dyadicShell` once their callers disappear.

## 3. Adapt the real place

Retain real `dyadicShell`, its coverage, and its actual depth geometry.
Extract the existing one gauge of size `L*2^i` without a singleton `Finset`.
Use `H_i=2^i`, `kappa=1`, and `sum_i H_i^(-1)=2`.

Recover the current intermediate `h_shells` bound by weakening the new
`2*Gamma.loss^(10^8*n^4)` factor to `Gamma.loss^(4*10^8*n^4)`.
The remaining normalization calculation and public statement can stay as they
are. This isolates the refactor from all later uses.

## 4. Remove the unused abstraction

Search all source files for `Gauge.IsShell`, `isShell_dyadicShell`,
`lintegral_le_of_shells`, `setLIntegral_le_inv_height`, and the old remote-shell
lemma. At this pin the only mathematical callers are the two adapters above;
`Lengths.lean` also needs a documentation update.

Do not remove `FiniteDepth`, `Depth`, `Gains`, `OneFrame`, the ideal-zeta
theory, or the real deep-vector result. Their deletion is not supported.

## 5. Acceptance conditions

1. Elaborate the replacement common module and both adapters with the pinned
   Lean v4.35.0 and Mathlib revision from the repository manifest.
2. Confirm identical types for the existing finite and real public bounds.
3. Build the downstream spanning and reduction modules and the five exports.
4. Print and compare the exported theorem types and their axiom dependencies.
5. Run the repository's normal comparator/checker gate for a final patch.
6. Report gross removed, added, and net source lines separately. Include shared
   dependencies; do not count comments, old proposal targets, or moved proofs
   as achieved mathematical reductions.

The exact-arithmetic and source scripts in this archive are preparatory checks.
They do not replace any of these Lean acceptance conditions.

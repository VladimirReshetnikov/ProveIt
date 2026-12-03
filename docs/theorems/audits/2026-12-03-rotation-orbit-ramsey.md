# Audit: two conflicting Ramsey thresholds for independent rotation orbits

Date: 3 December 2026. Scope: two delivered packages that contradict each other.

- [`independent_rotation_ramsey_sharp_thresholds`](../packages/combinatorics/independent_rotation_ramsey_sharp_thresholds/paper.tex)
  (`thm:main`): for 2 ≤ k ≤ 11 every sample of at most Q+4k−3 = 2k²+6k−2
  points is Ramsey. Here Q = 2k²+2k+1.
- [`independent_phase_ramsey_exact_threshold`](../packages/combinatorics/independent_phase_ramsey_exact_threshold/paper.tex)
  (`thm:general`): for k ≥ 3 every sample of at least Q+max(2k+2, 9) points is
  non-Ramsey, and every centrally symmetric sample of Q+2k+2 points is
  non-Ramsey.

Both concern the orbit p_n = (w₁ Re z₁ⁿ, w₁ Im z₁ⁿ, …, w_k Re z_kⁿ, w_k Im z_kⁿ),
with algebraically independent unit phases z_i. For k = 3 the first claim makes
every sample of at most 34 points Ramsey, while the second makes every
centrally symmetric 33-point sample, and every sample of at least 34 points,
non-Ramsey. They agree for k = 2.

## Verdict

**The sharp-threshold package is right; `thm:general` of the exact-threshold
package is false for k ≥ 3.** The statements `thm:two`, `thm:20`,
`thm:decision` and `cor:sym` concern k = 2 and are unaffected.

Both packages reduce Ramsey-ness, through the imported family-172
classification, to the same second-order dual system: symmetric k × k matrices
F(t) with entries in span{tⁿ : n ∈ S} satisfying

- F(λ_q) = 0 for every q in D+D;
- F′(λ_q) d = 0 for every d in the direction space E_q.

At a cross node λ = x_i^σ x_j^τ the direction is d = σe_i − τe_j. The
condition F′(λ) d = 0 is a vector equation, so it gives one scalar condition
for each row r = 1, …, k:

  σ H_{ri}(λ) = τ H_{rj}(λ).

The sharp-threshold paper keeps all k rows. It writes the rows r ∉ {i, j} as
its "third vertex" equations (`eq:third`), and its row count 2k³ includes
them.

The exact-threshold paper's reduced system (`eq:Hconditions`) keeps only the
rows r = i and r = j. The proof of `thm:general` (section "More than two
independent phases") builds H_{ij} with conditions only at its own axis and
cross nodes. It never imposes σH_{ℓi}(λ) = τH_{ℓj}(λ) for a third index ℓ,
so its "dual solutions" are not solutions. For k = 2 there is no third
index, which is why the two papers agree there.

The package's own verifier builds the full system, with all rows, but runs it
only at k = 2. The k ≥ 3 theorem was therefore never checked by computation.

## Independent computation

[`rotation_orbit_dual.py`](rotation_orbit_dual.py) implements the dual system
directly from the classification's equations. It is independent of both
packages' code. It works modulo the prime 2⁶¹−1, at the specialization
x = (2, 3) or (2, 3, 5) and at a random one.

A zero kernel at one specialization certifies a zero kernel over K(x), via a
nonzero minor, and hence Ramsey-ness by the packages' common jet lemma. A
non-zero kernel is evidence of the generic rank.

| k | Sample | Full system | Without the third-row conditions |
|---|---|---|---|
| 3 | centrally symmetric −16…16 (33 points) | kernel 0: **Ramsey** | kernel 3, obstruction (the refuted claim) |
| 3 | consecutive 0…33 (34 points) | kernel 0: **Ramsey** | |
| 3 | three random 34-subsets of [−60, 60] | kernel 0: **Ramsey** | |
| 3 | consecutive 0…34 (35 points) | kernel 3, obstruction: non-Ramsey | |
| 3 | 0…35 minus an interior index (35 points) | kernel 0: Ramsey | |
| 3 | consecutive 0…35 and two random 36-subsets | kernel 6, obstruction: non-Ramsey | |
| 4 | centrally symmetric −25…25 (51 points) | kernel 0: **Ramsey** | kernel 10, obstruction (the refuted claim) |
| 4 | consecutive 0…53 (54 points) | kernel 0: **Ramsey** | |
| 2 | symmetric −9…9 (19 points); 20-point samples | obstruction: non-Ramsey (both papers agree) | |

The k = 3 and k = 4 rows marked **Ramsey** are certified counterexamples to
`thm:general`. Like everything in both packages, they are conditional on the
imported classification. Every other row agrees with the sharp-threshold
paper's `thm:main` and its interior-deletion proposition.

## What this audit does not cover

- It does not re-derive the jet lemma or the confluence argument of the
  sharp-threshold paper. Both packages share the former.
- It does not check the paper's modular certificates beyond k = 3, apart from
  the single k = 4 sample above.
- It does not independently verify the imported family-172 classification.

## Follow-up

The exact-threshold package was then corrected to its valid content:
- `thm:general`, its proof section and the bounds table were removed;
- the general reduction `eq:Hconditions` now includes the third-row
  conditions;
- the paper points to the sharp-threshold package for three or more phases.

The consequential-results review cites only the k = 2 statements of the
exact-threshold package.

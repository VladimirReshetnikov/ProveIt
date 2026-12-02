import IPRADerivations.AnalyticNumberTheory.GRH.EvaluatorTable
import IPRADerivations.AnalyticNumberTheory.GRH.RealCharClosure

/-!
# GRH in iPRA, step 69: the twisted evaluator vector and its evaluations

The formal chapter `dsk:group-twist` of the translation report (`disks.tex`, lines 1046–1066): for an odd
prime `d` coprime to the base modulus `Q` and `κ(n) = (n/d)`, the auxiliary twist needs only the family
`χκ`, `χ mod Q`, tested with the `φ(Q)`-dimensional vector

    U_N^κ = Σ_{n≤N, (n,Q)=1} κ(n) n^(−s) [n mod Q],

with no principal correction. Over `ℕ` the coefficients `κ(n) ∈ {−1, 0, 1}` make `U^κ` a signed element
`(U⁺, U⁻)`: the positive part carries `κ⁺(n) = quadP(n mod d, d)`, the negative part
`κ⁻(n) = quadM(n mod d, d)` (`GRH/QuadraticCharacter`). Each part is the evaluator table `tabB` of step 63
(`GRH/EvaluatorTable`) for the product weight `W(n, y) · κ^±(n mod d, d)`, so the evaluations reduce to
`tab_weighted` (the computation behind `tab_eval_pos`/`tab_eval_neg`), `sum_add`, and, at the principal
character, `et_tab_unit_mass`, `et_zero_weight` and `tab_mass`. The weights are an arbitrary body `W`.

**Packings.**

* `twWB W κ` (the twisted weight), read at `m` and `⟨y, ⟨d, d⟩⟩`: `W(m, y) · κ(m mod d, d)`. It is the
  product `rccFstB W * rccSndB (liftB κ)` of the compiled bodies of `GRH/RealCharClosure` (`liftB κ` read at
  `⟨d, d⟩` is `κ(m mod d, d)`); `tw_w_read`.
* `twTabB W κ = tabB (twWB W κ)`, read at the residue `c` and `twPar N Q y d = ⟨N, ⟨Q, ⟨y, ⟨d, d⟩⟩⟩⟩`:
  `Σ_{n<N} [gcd(n+1, Q) = 1] · [(n+1) mod Q = c] · W(n+1, y) · κ((n+1) mod d, d)`.
  The signed vector is `(twTabPB W, twTabMB W) = (twTabB W quadP, twTabB W quadM)`.
* `twSerPB W χp χm`, `twSerMB W χp χm` (the signed twisted series terms), read at `n` and
  `twSerPar Q y d t = ⟨Q, ⟨⟨y, ⟨d, d⟩⟩, t⟩⟩`: the sums `addBody` of two `tabSerB` terms; pointwise
  (`tw_serP_at`, `tw_serM_at`)

      twSerPB(n) = [gcd(n+1, Q) = 1] W(n+1, y) (κ⁺(n+1) χ⁺((n+1) mod Q, t) + κ⁻(n+1) χ⁻((n+1) mod Q, t)),
      twSerMB(n) = [gcd(n+1, Q) = 1] W(n+1, y) (κ⁺(n+1) χ⁻((n+1) mod Q, t) + κ⁻(n+1) χ⁺((n+1) mod Q, t)),

  with `κ^±(n+1) = quadP/quadM((n+1) mod d, d)`: the weighted series of the product character `χκ` in signed
  form (cf. `mulPB`/`mulMB`).
* The principal series term is `tabMassB (twWB W κ)` read at `⟨Q, ⟨y, ⟨d, d⟩⟩⟩`:
  `[gcd(n+1, Q) = 1] · (W(n+1, y) · κ((n+1) mod d, d))` (`tw_mass_at`).

**Results** (arbitrary bodies `W`, `χ⁺`, `χ⁻`; no character hypotheses).

1. `tw_eval_pos`, `tw_eval_neg` (`Q ≥ 1`): `evP (U⁺, U⁻) = Σ_{n<N} twSerPB(n)` and
   `evM (U⁺, U⁻) = Σ_{n<N} twSerMB(n)` (`tab_weighted` for each part, then `sum_add` twice).
2. `tw_eval_principal_pos`, `tw_eval_principal_neg` (`χ⁺ = S = gaUnitB`, `χ⁻ = 0`, `t = Q`, `Q ≥ 1`, as in
   `reg_eval_principal_*`): `evP = Σ_{n<N} [gcd(n+1, Q) = 1] W(n+1, y) κ⁺(n+1)` and the same for `evM` with
   `κ⁻`: the unit factor of `χ₀` is absorbed by the table's own unit factor (`et_tab_unit_mass`), which is
   why `dsk:group-twist` needs no principal correction. The intermediate forms `tw_eval_principal_pos_tab`,
   `tw_eval_principal_neg_tab` state the evaluations as the masses `Σ_{c<Q} U^±(c)`.
3. `tw_series_twistP`, `tw_series_twistM` (`Q ≥ 1`): the principal summand of 2 is
   `W(n+1, y) · quadTwistP(n+1)` (resp. `quadTwistM`), the twisted real character of `GRH/RealCharClosure`
   read at `n + 1` and `quadTwistPar d Q` (`tw_twistP_at`, `tw_twistM_at` via `rcc_readP`/`rcc_readM`/
   `rcc_lift_read`; `prinP((n+1) mod Q, Q) = [gcd(n+1, Q) = 1]` by `Multiplicative.gcd_rem`, `tw_prin_rem`).
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_le absd_sum absd_scale adB inst2_adB)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Definitions -/

/-- The twisted weight `W(m, fst z) · κ(m mod fst (snd z), snd (snd z))`; at `z = ⟨y, ⟨d, d⟩⟩` it reads
`W(m, y) · κ(m mod d, d)`. -/
def twWB (W κ : PTm 2) : PTm 2 := rccFstB W * rccSndB (liftB κ)

/-- The twisted table `Σ_{n<N} [gcd(n+1, Q) = 1] [(n+1) mod Q = c] W(n+1, y) κ((n+1) mod d, d)`, read at
`twPar N Q y d`. -/
abbrev twTabB (W κ : PTm 2) : PTm 2 := tabB (twWB W κ)

/-- The positive part of `U^κ` (coefficient `κ⁺ = quadP`). -/
abbrev twTabPB (W : PTm 2) : PTm 2 := twTabB W quadP

/-- The negative part of `U^κ` (coefficient `κ⁻ = quadM`). -/
abbrev twTabMB (W : PTm 2) : PTm 2 := twTabB W quadM

/-- The parameter `⟨N, ⟨Q, ⟨y, ⟨d, d⟩⟩⟩⟩` of the twisted table. -/
abbrev twPar (N Q y d : PTm k) : PTm k := tabPar N Q (pairT y (pairT d d))

/-- The parameter `⟨Q, ⟨⟨y, ⟨d, d⟩⟩, t⟩⟩` of the twisted series. -/
abbrev twSerPar (Q y d t : PTm k) : PTm k := pairT Q (pairT (pairT y (pairT d d)) t)

/-- The positive twisted series term `κ⁺ χ⁺ + κ⁻ χ⁻` (times `[gcd(n+1, Q) = 1] W(n+1, y)`). -/
abbrev twSerPB (W χp χm : PTm 2) : PTm 2 :=
  addBody (tabSerB (twWB W quadP) χp) (tabSerB (twWB W quadM) χm)

/-- The negative twisted series term `κ⁺ χ⁻ + κ⁻ χ⁺` (times `[gcd(n+1, Q) = 1] W(n+1, y)`). -/
abbrev twSerMB (W χp χm : PTm 2) : PTm 2 :=
  addBody (tabSerB (twWB W quadP) χm) (tabSerB (twWB W quadM) χp)

/-! ## Reading the twisted weight -/

theorem inst2_twWB (W κ : PTm 2) (m z : PTm k) :
    inst2 (twWB W κ) m z = inst2 W m (fstT z) * inst2 κ (rem m (fstT (sndT z))) (sndT (sndT z)) := by
  have e : inst2 (twWB W κ) m z = inst2 (rccFstB W) m z * inst2 (rccSndB (liftB κ)) m z := by
    first
    | (simp only [twWB, inst2, PTm.subst_mul]; done)
    | (simp [twWB, inst2]; done)
  rw [e]
  first
  | (rw [inst2_rccFstB, inst2_rccSndB, inst2_liftB]; done)
  | (simp only [inst2_rccFstB, inst2_rccSndB, inst2_liftB]; done)
  | (rw [inst2_rccFstB, inst2_rccSndB, inst2_liftB])

/-- `twWB W κ` at `⟨y, ⟨d, d⟩⟩` reads `W(m, y) · κ(m mod d, d)`. -/
theorem tw_w_read (W κ : PTm 2) (m y d : PTm k) :
    Γ ⊢[PRAAx] inst2 (twWB W κ) m (pairT y (pairT d d)) ≐ inst2 W m y * inst2 κ (rem m d) d := by
  rw [inst2_twWB]
  have h2 : Γ ⊢[PRAAx] sndT (pairT y (pairT d d)) ≐ pairT d d := LeanProofs.IPRA.snd_pair y (pairT d d)
  have hd1 : Γ ⊢[PRAAx] fstT (sndT (pairT y (pairT d d))) ≐ d :=
    (congrFstT h2).eqTrans (LeanProofs.IPRA.fst_pair d d)
  have hd2 : Γ ⊢[PRAAx] sndT (sndT (pairT y (pairT d d))) ≐ d :=
    (congrSndT h2).eqTrans (LeanProofs.IPRA.snd_pair d d)
  exact congrMul (congrInst2 W (.eqRefl m) (LeanProofs.IPRA.fst_pair y (pairT d d)))
    (congrInst2 κ (congrAp2 remF (.eqRefl m) hd1) hd2)

/-- The principal series term: `[gcd(n+1, Q) = 1] · (W(n+1, y) · κ((n+1) mod d, d))`. -/
theorem tw_mass_at (W κ : PTm 2) (n Q y d : PTm k) :
    Γ ⊢[PRAAx] inst2 (tabMassB (twWB W κ)) n (pairT Q (pairT y (pairT d d))) ≐
      eqb (gcd (succ n) Q) (succ zero) * (inst2 W (succ n) y * inst2 κ (rem (succ n) d) d) :=
  (et_mass_at (twWB W κ) n Q (pairT y (pairT d d))).eqTrans
    (congrMul (.eqRefl _) (tw_w_read W κ (succ n) y d))

theorem tw_ring_ser (G V A X B Y : PTm k) :
    Γ ⊢[PRAAx] (G * (V * A)) * X + (G * (V * B)) * Y ≐ (G * V) * (A * X + B * Y) := by ipra_ring

/-- A twisted series term: `[gcd(n+1, Q) = 1] W(n+1, y) κ(n+1) · χ((n+1) mod Q, t)`. -/
theorem tw_ser_term (W κ χ : PTm 2) (n Q y d t : PTm k) :
    Γ ⊢[PRAAx] inst2 (tabSerB (twWB W κ) χ) n (pairT Q (pairT (pairT y (pairT d d)) t)) ≐
      (eqb (gcd (succ n) Q) (succ zero) * (inst2 W (succ n) y * inst2 κ (rem (succ n) d) d)) *
        inst2 χ (rem (succ n) Q) t :=
  (et_ser_at (twWB W κ) χ n Q (pairT y (pairT d d)) t).eqTrans
    (congrMul (congrMul (.eqRefl _) (tw_w_read W κ (succ n) y d)) (.eqRefl _))

/-- The positive twisted series term:
`[gcd(n+1, Q) = 1] W(n+1, y) (κ⁺(n+1) χ⁺((n+1) mod Q, t) + κ⁻(n+1) χ⁻((n+1) mod Q, t))`. -/
theorem tw_serP_at (W χp χm : PTm 2) (n Q y d t : PTm k) :
    Γ ⊢[PRAAx] inst2 (twSerPB W χp χm) n (twSerPar Q y d t) ≐
      (eqb (gcd (succ n) Q) (succ zero) * inst2 W (succ n) y) *
        (inst2 quadP (rem (succ n) d) d * inst2 χp (rem (succ n) Q) t +
          inst2 quadM (rem (succ n) d) d * inst2 χm (rem (succ n) Q) t) := by
  have e0 : inst2 (twSerPB W χp χm) n (twSerPar Q y d t) =
      inst2 (tabSerB (twWB W quadP) χp) n (pairT Q (pairT (pairT y (pairT d d)) t)) +
        inst2 (tabSerB (twWB W quadM) χm) n (pairT Q (pairT (pairT y (pairT d d)) t)) :=
    inst2_addBody _ _ _ _
  rw [e0]
  exact (congrAdd (tw_ser_term W quadP χp n Q y d t) (tw_ser_term W quadM χm n Q y d t)).eqTrans
    (tw_ring_ser _ _ _ _ _ _)

/-- The negative twisted series term:
`[gcd(n+1, Q) = 1] W(n+1, y) (κ⁺(n+1) χ⁻((n+1) mod Q, t) + κ⁻(n+1) χ⁺((n+1) mod Q, t))`. -/
theorem tw_serM_at (W χp χm : PTm 2) (n Q y d t : PTm k) :
    Γ ⊢[PRAAx] inst2 (twSerMB W χp χm) n (twSerPar Q y d t) ≐
      (eqb (gcd (succ n) Q) (succ zero) * inst2 W (succ n) y) *
        (inst2 quadP (rem (succ n) d) d * inst2 χm (rem (succ n) Q) t +
          inst2 quadM (rem (succ n) d) d * inst2 χp (rem (succ n) Q) t) := by
  have e0 : inst2 (twSerMB W χp χm) n (twSerPar Q y d t) =
      inst2 (tabSerB (twWB W quadP) χm) n (pairT Q (pairT (pairT y (pairT d d)) t)) +
        inst2 (tabSerB (twWB W quadM) χp) n (pairT Q (pairT (pairT y (pairT d d)) t)) :=
    inst2_addBody _ _ _ _
  rw [e0]
  exact (congrAdd (tw_ser_term W quadP χm n Q y d t) (tw_ser_term W quadM χp n Q y d t)).eqTrans
    (tw_ring_ser _ _ _ _ _ _)

/-! ## Target 1: the evaluations of the signed twisted vector -/

/-- Target 1, positive part: `evP (U⁺, U⁻) = Σ_{n<N} twSerPB(n)` for `Q ≥ 1`. -/
theorem tw_eval_pos (W χp χm : PTm 2) {N Q y d t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] evP (twTabPB W) (twTabMB W) χp χm Q (twPar N Q y d) t ≐
      ap2 (sumF (twSerPB W χp χm)) N (twSerPar Q y d t) := by
  have h1 : Γ ⊢[PRAAx] evP (twTabPB W) (twTabMB W) χp χm Q (twPar N Q y d) t ≐
      ap2 (sumF (gaEvB (tabB (twWB W quadP)) χp)) Q (pairT (tabPar N Q (pairT y (pairT d d))) t) +
        ap2 (sumF (gaEvB (tabB (twWB W quadM)) χm)) Q (pairT (tabPar N Q (pairT y (pairT d d))) t) :=
    sum_add (gaEvB (tabB (twWB W quadP)) χp) (gaEvB (tabB (twWB W quadM)) χm) Q
      (pairT (tabPar N Q (pairT y (pairT d d))) t)
  have h2 : Γ ⊢[PRAAx]
      ap2 (sumF (gaEvB (tabB (twWB W quadP)) χp)) Q (pairT (tabPar N Q (pairT y (pairT d d))) t) +
        ap2 (sumF (gaEvB (tabB (twWB W quadM)) χm)) Q (pairT (tabPar N Q (pairT y (pairT d d))) t) ≐
      ap2 (sumF (tabSerB (twWB W quadP) χp)) N (pairT Q (pairT (pairT y (pairT d d)) t)) +
        ap2 (sumF (tabSerB (twWB W quadM) χm)) N (pairT Q (pairT (pairT y (pairT d d)) t)) :=
    congrAdd (tab_weighted (twWB W quadP) χp (N := N) (y := pairT y (pairT d d)) (t := t) hq)
      (tab_weighted (twWB W quadM) χm (N := N) (y := pairT y (pairT d d)) (t := t) hq)
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (twSerPB W χp χm)) N (twSerPar Q y d t) ≐
      ap2 (sumF (tabSerB (twWB W quadP) χp)) N (pairT Q (pairT (pairT y (pairT d d)) t)) +
        ap2 (sumF (tabSerB (twWB W quadM) χm)) N (pairT Q (pairT (pairT y (pairT d d)) t)) :=
    sum_add (tabSerB (twWB W quadP) χp) (tabSerB (twWB W quadM) χm) N
      (pairT Q (pairT (pairT y (pairT d d)) t))
  exact h1.eqTrans (h2.eqTrans h3.eqSymm)

/-- Target 1, negative part: `evM (U⁺, U⁻) = Σ_{n<N} twSerMB(n)` for `Q ≥ 1`. -/
theorem tw_eval_neg (W χp χm : PTm 2) {N Q y d t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] evM (twTabPB W) (twTabMB W) χp χm Q (twPar N Q y d) t ≐
      ap2 (sumF (twSerMB W χp χm)) N (twSerPar Q y d t) := by
  have h1 : Γ ⊢[PRAAx] evM (twTabPB W) (twTabMB W) χp χm Q (twPar N Q y d) t ≐
      ap2 (sumF (gaEvB (tabB (twWB W quadP)) χm)) Q (pairT (tabPar N Q (pairT y (pairT d d))) t) +
        ap2 (sumF (gaEvB (tabB (twWB W quadM)) χp)) Q (pairT (tabPar N Q (pairT y (pairT d d))) t) :=
    sum_add (gaEvB (tabB (twWB W quadP)) χm) (gaEvB (tabB (twWB W quadM)) χp) Q
      (pairT (tabPar N Q (pairT y (pairT d d))) t)
  have h2 : Γ ⊢[PRAAx]
      ap2 (sumF (gaEvB (tabB (twWB W quadP)) χm)) Q (pairT (tabPar N Q (pairT y (pairT d d))) t) +
        ap2 (sumF (gaEvB (tabB (twWB W quadM)) χp)) Q (pairT (tabPar N Q (pairT y (pairT d d))) t) ≐
      ap2 (sumF (tabSerB (twWB W quadP) χm)) N (pairT Q (pairT (pairT y (pairT d d)) t)) +
        ap2 (sumF (tabSerB (twWB W quadM) χp)) N (pairT Q (pairT (pairT y (pairT d d)) t)) :=
    congrAdd (tab_weighted (twWB W quadP) χm (N := N) (y := pairT y (pairT d d)) (t := t) hq)
      (tab_weighted (twWB W quadM) χp (N := N) (y := pairT y (pairT d d)) (t := t) hq)
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (twSerMB W χp χm)) N (twSerPar Q y d t) ≐
      ap2 (sumF (tabSerB (twWB W quadP) χm)) N (pairT Q (pairT (pairT y (pairT d d)) t)) +
        ap2 (sumF (tabSerB (twWB W quadM) χp)) N (pairT Q (pairT (pairT y (pairT d d)) t)) :=
    sum_add (tabSerB (twWB W quadP) χm) (tabSerB (twWB W quadM) χp) N
      (pairT Q (pairT (pairT y (pairT d d)) t))
  exact h1.eqTrans (h2.eqTrans h3.eqSymm)

/-- Target 1, both parts as one formula. -/
theorem tw_eval (W χp χm : PTm 2) {N Q y d t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] (evP (twTabPB W) (twTabMB W) χp χm Q (twPar N Q y d) t ≐
        ap2 (sumF (twSerPB W χp χm)) N (twSerPar Q y d t)) ⋏
      (evM (twTabPB W) (twTabMB W) χp χm Q (twPar N Q y d) t ≐
        ap2 (sumF (twSerMB W χp χm)) N (twSerPar Q y d t)) :=
  .andI (tw_eval_pos W χp χm hq) (tw_eval_neg W χp χm hq)

/-! ## Target 2: the principal character needs no correction -/

/-- At the principal character (`χ⁺ = S`, `χ⁻ = 0`, `t = Q`), `evP (U⁺, U⁻) = Σ_{c<Q} U⁺(c)`. -/
theorem tw_eval_principal_pos_tab (W : PTm 2) {N Q y d : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] evP (twTabPB W) (twTabMB W) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q ≐
      ap2 (sumF (twTabPB W)) Q (twPar N Q y d) := by
  have h1 : Γ ⊢[PRAAx] evP (twTabPB W) (twTabMB W) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q ≐
      ap2 (sumF (gaEvB (tabB (twWB W quadP)) gaUnitB)) Q (pairT (twPar N Q y d) Q) +
        ap2 (sumF (gaEvB (tabB (twWB W quadM)) (zero : PTm 2))) Q (pairT (twPar N Q y d) Q) :=
    sum_add (gaEvB (tabB (twWB W quadP)) gaUnitB) (gaEvB (tabB (twWB W quadM)) (zero : PTm 2)) Q
      (pairT (twPar N Q y d) Q)
  have hT : Γ ⊢[PRAAx] ap2 (sumF (gaEvB (tabB (twWB W quadP)) gaUnitB)) Q (pairT (twPar N Q y d) Q) ≐
      ap2 (sumF (tabB (twWB W quadP))) Q (twPar N Q y d) :=
    et_tab_unit_mass (twWB W quadP) (N := N) (y := pairT y (pairT d d)) hq
  have h0 : Γ ⊢[PRAAx]
      ap2 (sumF (gaEvB (tabB (twWB W quadM)) (zero : PTm 2))) Q (pairT (twPar N Q y d) Q) ≐ zero :=
    et_zero_weight (tabB (twWB W quadM)) Q (twPar N Q y d) Q
  exact h1.eqTrans ((congrAdd hT h0).eqTrans (add_zero _))

/-- At the principal character, `evM (U⁺, U⁻) = Σ_{c<Q} U⁻(c)`. -/
theorem tw_eval_principal_neg_tab (W : PTm 2) {N Q y d : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] evM (twTabPB W) (twTabMB W) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q ≐
      ap2 (sumF (twTabMB W)) Q (twPar N Q y d) := by
  have h1 : Γ ⊢[PRAAx] evM (twTabPB W) (twTabMB W) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q ≐
      ap2 (sumF (gaEvB (tabB (twWB W quadP)) (zero : PTm 2))) Q (pairT (twPar N Q y d) Q) +
        ap2 (sumF (gaEvB (tabB (twWB W quadM)) gaUnitB)) Q (pairT (twPar N Q y d) Q) :=
    sum_add (gaEvB (tabB (twWB W quadP)) (zero : PTm 2)) (gaEvB (tabB (twWB W quadM)) gaUnitB) Q
      (pairT (twPar N Q y d) Q)
  have h0 : Γ ⊢[PRAAx]
      ap2 (sumF (gaEvB (tabB (twWB W quadP)) (zero : PTm 2))) Q (pairT (twPar N Q y d) Q) ≐ zero :=
    et_zero_weight (tabB (twWB W quadP)) Q (twPar N Q y d) Q
  have hT : Γ ⊢[PRAAx] ap2 (sumF (gaEvB (tabB (twWB W quadM)) gaUnitB)) Q (pairT (twPar N Q y d) Q) ≐
      ap2 (sumF (tabB (twWB W quadM))) Q (twPar N Q y d) :=
    et_tab_unit_mass (twWB W quadM) (N := N) (y := pairT y (pairT d d)) hq
  exact h1.eqTrans ((congrAdd h0 hT).eqTrans (zero_add _))

/-- Target 2, positive part: at the principal character,
`evP (U⁺, U⁻) = Σ_{n<N} [gcd(n+1, Q) = 1] W(n+1, y) κ⁺(n+1)` (summands `tw_mass_at`). -/
theorem tw_eval_principal_pos (W : PTm 2) {N Q y d : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] evP (twTabPB W) (twTabMB W) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q ≐
      ap2 (sumF (tabMassB (twWB W quadP))) N (pairT Q (pairT y (pairT d d))) :=
  (tw_eval_principal_pos_tab W (N := N) (y := y) (d := d) hq).eqTrans
    (tab_mass (twWB W quadP) (N := N) (y := pairT y (pairT d d)) hq)

/-- Target 2, negative part: at the principal character,
`evM (U⁺, U⁻) = Σ_{n<N} [gcd(n+1, Q) = 1] W(n+1, y) κ⁻(n+1)`. -/
theorem tw_eval_principal_neg (W : PTm 2) {N Q y d : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] evM (twTabPB W) (twTabMB W) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q ≐
      ap2 (sumF (tabMassB (twWB W quadM))) N (pairT Q (pairT y (pairT d d))) :=
  (tw_eval_principal_neg_tab W (N := N) (y := y) (d := d) hq).eqTrans
    (tab_mass (twWB W quadM) (N := N) (y := pairT y (pairT d d)) hq)

/-- Target 2, both parts as one formula. -/
theorem tw_eval_principal (W : PTm 2) {N Q y d : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] (evP (twTabPB W) (twTabMB W) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q ≐
        ap2 (sumF (tabMassB (twWB W quadP))) N (pairT Q (pairT y (pairT d d)))) ⋏
      (evM (twTabPB W) (twTabMB W) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q ≐
        ap2 (sumF (tabMassB (twWB W quadM))) N (pairT Q (pairT y (pairT d d)))) :=
  .andI (tw_eval_principal_pos W hq) (tw_eval_principal_neg W hq)

/-! ## Target 3: the principal summand is the twisted real character -/

/-- `prinP(m mod Q, Q) = [gcd(m, Q) = 1]` for `Q ≥ 1`. -/
theorem tw_prin_rem (m : PTm k) {Q : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] inst2 prinP (rem m Q) Q ≐ eqb (gcd m Q) (succ zero) := by
  rw [inst2_prinP]
  exact Common.congrEqb (Multiplicative.gcd_rem (Common.pos_of_one_le hq) m) (.eqRefl _)

/-- The lifted principal negative part vanishes. -/
theorem tw_prinM_lift (c Q : PTm k) : Γ ⊢[PRAAx] inst2 (liftB prinM) c (pairT Q Q) ≐ zero := by
  refine (rcc_lift_read prinM c Q Q).eqTrans ?_
  first
  | (rw [inst2_prinM]; exact .eqRefl _)
  | (rw [inst2_prinM])

/-- `quadTwistP(c) = quadP(c mod d, d) · prinP(c mod Q, Q)`. -/
theorem tw_twistP_at (c d Q : PTm k) :
    Γ ⊢[PRAAx] inst2 quadTwistP c (quadTwistPar d Q) ≐ inst2 quadP (rem c d) d * inst2 prinP (rem c Q) Q := by
  have r : Γ ⊢[PRAAx] inst2 quadTwistP c (quadTwistPar d Q) ≐
      inst2 (liftB quadP) c (pairT d d) * inst2 (liftB prinP) c (pairT Q Q) +
        inst2 (liftB quadM) c (pairT d d) * inst2 (liftB prinM) c (pairT Q Q) :=
    rcc_readP (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM) c (pairT d d) (pairT Q Q)
  have e : Γ ⊢[PRAAx] inst2 (liftB quadP) c (pairT d d) * inst2 (liftB prinP) c (pairT Q Q) +
        inst2 (liftB quadM) c (pairT d d) * inst2 (liftB prinM) c (pairT Q Q) ≐
      inst2 quadP (rem c d) d * inst2 prinP (rem c Q) Q :=
    (congrAdd (congrMul (rcc_lift_read quadP c d d) (rcc_lift_read prinP c Q Q))
      (mul_eq_zero_of_right (tw_prinM_lift c Q))).eqTrans (add_zero _)
  exact r.eqTrans e

/-- `quadTwistM(c) = quadM(c mod d, d) · prinP(c mod Q, Q)`. -/
theorem tw_twistM_at (c d Q : PTm k) :
    Γ ⊢[PRAAx] inst2 quadTwistM c (quadTwistPar d Q) ≐ inst2 quadM (rem c d) d * inst2 prinP (rem c Q) Q := by
  have r : Γ ⊢[PRAAx] inst2 quadTwistM c (quadTwistPar d Q) ≐
      inst2 (liftB quadP) c (pairT d d) * inst2 (liftB prinM) c (pairT Q Q) +
        inst2 (liftB quadM) c (pairT d d) * inst2 (liftB prinP) c (pairT Q Q) :=
    rcc_readM (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM) c (pairT d d) (pairT Q Q)
  have e : Γ ⊢[PRAAx] inst2 (liftB quadP) c (pairT d d) * inst2 (liftB prinM) c (pairT Q Q) +
        inst2 (liftB quadM) c (pairT d d) * inst2 (liftB prinP) c (pairT Q Q) ≐
      inst2 quadM (rem c d) d * inst2 prinP (rem c Q) Q :=
    (congrAdd (mul_eq_zero_of_right (tw_prinM_lift c Q))
      (congrMul (rcc_lift_read quadM c d d) (rcc_lift_read prinP c Q Q))).eqTrans (zero_add _)
  exact r.eqTrans e

theorem tw_ring_swap (G V A : PTm k) : Γ ⊢[PRAAx] G * (V * A) ≐ V * (A * G) := by ipra_ring

/-- Target 3, positive part: the principal summand
`[gcd(n+1, Q) = 1] W(n+1, y) quadP((n+1) mod d, d)` is `W(n+1, y) · quadTwistP(n+1)` for `Q ≥ 1`. -/
theorem tw_series_twistP (W : PTm 2) (n : PTm k) {Q : PTm k} (y d : PTm k)
    (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] inst2 (tabMassB (twWB W quadP)) n (pairT Q (pairT y (pairT d d))) ≐
      inst2 W (succ n) y * inst2 quadTwistP (succ n) (quadTwistPar d Q) := by
  have l : Γ ⊢[PRAAx] inst2 (tabMassB (twWB W quadP)) n (pairT Q (pairT y (pairT d d))) ≐
      eqb (gcd (succ n) Q) (succ zero) * (inst2 W (succ n) y * inst2 quadP (rem (succ n) d) d) :=
    tw_mass_at W quadP n Q y d
  have r : Γ ⊢[PRAAx] inst2 W (succ n) y * inst2 quadTwistP (succ n) (quadTwistPar d Q) ≐
      inst2 W (succ n) y * (inst2 quadP (rem (succ n) d) d * eqb (gcd (succ n) Q) (succ zero)) :=
    congrMul (.eqRefl _) ((tw_twistP_at (succ n) d Q).eqTrans (congrMul (.eqRefl _) (tw_prin_rem (succ n) hq)))
  exact l.eqTrans ((tw_ring_swap _ _ _).eqTrans r.eqSymm)

/-- Target 3, negative part: the principal summand
`[gcd(n+1, Q) = 1] W(n+1, y) quadM((n+1) mod d, d)` is `W(n+1, y) · quadTwistM(n+1)` for `Q ≥ 1`. -/
theorem tw_series_twistM (W : PTm 2) (n : PTm k) {Q : PTm k} (y d : PTm k)
    (hq : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] inst2 (tabMassB (twWB W quadM)) n (pairT Q (pairT y (pairT d d))) ≐
      inst2 W (succ n) y * inst2 quadTwistM (succ n) (quadTwistPar d Q) := by
  have l : Γ ⊢[PRAAx] inst2 (tabMassB (twWB W quadM)) n (pairT Q (pairT y (pairT d d))) ≐
      eqb (gcd (succ n) Q) (succ zero) * (inst2 W (succ n) y * inst2 quadM (rem (succ n) d) d) :=
    tw_mass_at W quadM n Q y d
  have r : Γ ⊢[PRAAx] inst2 W (succ n) y * inst2 quadTwistM (succ n) (quadTwistPar d Q) ≐
      inst2 W (succ n) y * (inst2 quadM (rem (succ n) d) d * eqb (gcd (succ n) Q) (succ zero)) :=
    congrMul (.eqRefl _) ((tw_twistM_at (succ n) d Q).eqTrans (congrMul (.eqRefl _) (tw_prin_rem (succ n) hq)))
  exact l.eqTrans ((tw_ring_swap _ _ _).eqTrans r.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH

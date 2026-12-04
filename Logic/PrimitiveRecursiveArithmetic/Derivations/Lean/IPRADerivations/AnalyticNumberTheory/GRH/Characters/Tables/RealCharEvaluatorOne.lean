import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticSmoothingReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.EvaluatorTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.LogReading
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLogSum

/-!
# The dyadic real-character evaluator at one

The compiled root weight at exponent one is ordinary integer division. Factorial
clearing compares the rounded table with the exact finite reciprocal row, using
one unit of dyadic rounding error per summand.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSum (fact_quo)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (logCode)
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd)
open LeanProofs.IPRA.Geometry.HypercubeSplit (le_cancel_pos)

variable {k : Nat} {Γ : List (Fm PTm k)}

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

/-- At exponent one the compiled root weight is the dyadic numerator divided by
the positive index. -/
theorem root_weight_at_one (K i : PTm k) :
    Γ ⊢[PRAAx] rootWeight K one one (succ i) ≐ quo (pw two K) (succ i) := by
  let D := pw two K
  let n := succ i
  let j := quo D n
  have hD : Γ ⊢[PRAAx] pw two (K * one) ≐ D :=
    congrAp2 powF (Common.mul_one_right K) (.eqRefl _)
  have read (w : PTm k) : Γ ⊢[PRAAx] pw w one * pw n one ≐ n * w :=
    (congrMul (pw_one w) (pw_one n)).eqTrans (mul_comm _ _)
  exact rw_unique K one one n (Division.quo_le_self (Common.succ_pos i))
    (le_congr (read j).eqSymm hD.eqSymm (Division.mul_quo_le (Common.succ_pos i)))
    (.impI (le_congr (congrSucc hD.wk).eqSymm (read (succ j)).wk.eqSymm
      (Division.lt_mul_succ_quo (Common.succ_pos i))))

private theorem floor_cross (K i N : PTm k) (hi : Γ ⊢[PRAAx] lt i N) :
    let D := pw two K
    let F := fact N
    let W := rootWeight K one one (succ i)
    let H := quo F (succ i)
    Γ ⊢[PRAAx] le (F * W) (D * H) ⋏ le (D * H) (F * W + F) := by
  let D := pw two K
  let F := fact N
  let W := rootWeight K one one (succ i)
  let n := succ i
  let H := quo F n
  let R := quo D n
  have hF := fact_quo hi
  have hW := root_weight_at_one (Γ := Γ) K i
  have h := natEq hF
  have hw := natEq hW
  have e : Γ ⊢[PRAAx] H * (n * R) ≐ F * W := by
    ipra_lc [R, H, n, F, W, D] -𝔞 R * h - 𝔞 F * hw
  have es : Γ ⊢[PRAAx] H * (n * succ R) ≐ F * W + F := by
    ipra_lc [R, H, n, F, W, D] -𝔞 (succ R) * h - 𝔞 F * hw
  exact .andI
    (le_congr ((mul_comm (n * R) H).eqTrans e) (.eqRefl _)
      (mul_le_mul_right H (Division.mul_quo_le (x := D) (Common.succ_pos i))))
    (le_congr (mul_comm H D) es
      (mul_le_mul_left H (le_of_lt (Division.lt_mul_succ_quo (x := D) (Common.succ_pos i)))))

/-- The table parameter for the compiled evaluator at exponent one. -/
abbrev oneWeightParam (K : PTm k) : PTm k := pairT K (pairT one one)

/-- Both signed parts of the compiled dyadic table at exponent one. -/
def realOneTable (χp χm : PTm 2) (N q K t : PTm k) : ZT k :=
  ⟨evP (tabB rwG) (zero : PTm 2) χp χm q (tabPar N q (oneWeightParam K)) t,
    evM (tabB rwG) (zero : PTm 2) χp χm q (tabPar N q (oneWeightParam K)) t⟩

/-- The residue part already includes the unit indicator used by the evaluator. -/
abbrev charCarriesUnits (χ : PTm 2) (q t : PTm k) : Fm PTm k :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    (inst2 χ (var 0) (Syn.shift t) ≐ inst2 gaUnitB (var 0) (Syn.shift q) * inst2 χ (var 0) (Syn.shift t)))

/-- Move the residue support hypothesis under one binder. -/
theorem shift_char_carries_units (χ : PTm 2) {q t : PTm k}
    (hu : Γ ⊢[PRAAx] charCarriesUnits χ q t) :
    Γ.map Fm.shift ⊢[PRAAx] charCarriesUnits χ (Syn.shift q) (Syn.shift t) := by
  have h := hu.shift
  simp only [charCarriesUnits, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq,
    subst_lt, subst_inst2, PTm.subst_mul, Syn.subst_var, Syn.up_zero, subst_up_shift_pal] at h
  simpa only [charCarriesUnits, Syn.shift] using h

private theorem evaluator_support_at (χ : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] charCarriesUnits χ q t) (n : PTm k) :
    Γ ⊢[PRAAx] inst2 χ (rem n q) t ≐ eqb (gcd n q) one * inst2 χ (rem n q) t := by
  have hp := Common.pos_of_one_le hq
  have hc := hu.allE (rem n q)
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, PTm.subst_mul,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hc
  have h := Prf.impE hc (Multiplicative.rem_lt' hp n)
  rw [inst2_gaUnitB] at h
  exact h.eqTrans (congrMul (Common.congrEqb (Multiplicative.gcd_rem hp n) (.eqRefl _)) (.eqRefl _))

/-- A signed table summand at one reads the periodic character times the compiled root weight. -/
theorem real_one_table_series_at (χ : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] charCarriesUnits χ q t) (i K : PTm k) :
    Γ ⊢[PRAAx] inst2 (tabSerB rwG χ) i (pairT q (pairT (oneWeightParam K) t)) ≐
      inst2 (perB χ) (succ i) (pairT q t) * rootWeight K one one (succ i) := by
  let n := succ i
  let C := inst2 χ (rem n q) t
  let A := eqb (gcd n q) one
  let W := rootWeight K one one n
  have rearrange : Γ ⊢[PRAAx] (A * W) * C ≐ (A * C) * W := by ipra_ring
  exact (et_ser_at rwG χ i q (oneWeightParam K) t).eqTrans
    ((congrMul (congrMul (.eqRefl _) (rwG_at K one one n)) (.eqRefl _)).eqTrans
      (rearrange.eqTrans (congrMul ((evaluator_support_at χ hq hu n).eqSymm.eqTrans
        (perB_at χ n q t).eqSymm) (.eqRefl _))))

private theorem row_rounding (χ χ' : PTm 2) {N q K t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χ (var 0) (Syn.shift t) + inst2 χ' (var 0) (Syn.shift t)) one))
    (hu : Γ ⊢[PRAAx] charCarriesUnits χ q t) :
    let D := pw two K
    let F := fact N
    let T := ap2 (sumF (reciprocalCharacterBody χ)) N (pairT N (pairT q t))
    let U := ap2 (sumF (tabSerB rwG χ)) N (pairT q (pairT (oneWeightParam K) t))
    Γ ⊢[PRAAx] le (F * U) (D * T) ⋏ le (D * T) (F * U + F * N) := by
  let names := pairT q (pairT (oneWeightParam K) t)
  let recip := pairT N (pairT q t)
  let D := pw two K
  let F := fact N
  have point : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (le (Syn.shift F * inst2 (tabSerB rwG χ) (var 0) (Syn.shift names))
          (Syn.shift D * inst2 (reciprocalCharacterBody χ) (var 0) (Syn.shift recip)) ⋏
        le (Syn.shift D * inst2 (reciprocalCharacterBody χ) (var 0) (Syn.shift recip))
          (Syn.shift F * inst2 (tabSerB rwG χ) (var 0) (Syn.shift names) + Syn.shift F))) := by
    refine .allI (.impI ?_)
    let N' := Syn.shift N
    let K' := Syn.shift K
    let q' := Syn.shift q
    let t' := Syn.shift t
    let Ctx := lt (var 0) N' :: Γ.map Fm.shift
    let i : PTm (k + 1) := var 0
    let a := inst2 (perB χ) (succ i) (pairT q' t')
    let W := rootWeight K' one one (succ i)
    let H := quo (fact N') (succ i)
    have atBound := floor_cross (Γ := Ctx) K' i N' Prf.hyp0
    have bound := real_periodic_bound_at (Γ := Ctx) χ χ' (Order.shift_one_le hq).wk (etl_shift_bound χ χ' hb).wk (succ i)
    have ha : Ctx ⊢[PRAAx] le a one := le_trans (le_add_right _ _) bound
    have hw := real_one_table_series_at (Γ := Ctx) χ (Order.shift_one_le hq).wk
      (shift_char_carries_units χ hu).wk i K'
    have hh := reciprocal_character_at (Γ := Ctx) χ i N' (pairT q' t')
    have es : Ctx ⊢[PRAAx] fact N' * (a * W) ≐ a * (fact N' * W) := by ipra_ring
    have et : Ctx ⊢[PRAAx] pw two K' * (a * H) ≐ a * (pw two K' * H) := by ipra_ring
    have eS := (congrMul (.eqRefl (fact N')) hw).eqTrans es
    have eT := (congrMul (.eqRefl (pw two K')) hh).eqTrans et
    have hF : Syn.shift F = fact N' := by simp [Syn.shift, F, N', fact]
    have hD : Syn.shift D = pw two K' := by simp [Syn.shift, D, K', pw, two]
    have h1 : Syn.shift (one : PTm k) = one := by simp [Syn.shift]
    simp only [names, recip, oneWeightParam, shift_pairT, hF, hD, h1]
    refine .andI (le_congr eS.eqSymm eT.eqSymm (mul_le_mul_left a atBound.andE₁)) ?_
    refine le_congr eT.eqSymm (congrAdd eS.eqSymm (.eqRefl _)) ?_
    refine le_trans (mul_le_mul_left a atBound.andE₂) ?_
    exact le_congr (mul_add _ _ _).eqSymm (.eqRefl _)
      (add_le_add_left _ (le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ ha)))
  have lo := sum_scaled_le_weighted_pair (tabSerB rwG χ) (reciprocalCharacterBody χ) (var 1 : PTm 2)
    F D zero names recip one N (.allI (.impI (by
      refine le_congr (.eqRefl _) ?_ (Prf.impE point.allOpen.wk Prf.hyp0).andE₁
      simp only [show Syn.shift (zero : PTm k) = zero by simp [Syn.shift]]
      exact ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)).eqSymm)))
  have hi := sum_scaled_le_weighted_pair (reciprocalCharacterBody χ) (tabSerB rwG χ) (var 1 : PTm 2)
    D F F recip names one N (.allI (.impI (by
      refine le_congr (.eqRefl _) ?_ (Prf.impE point.allOpen.wk Prf.hyp0).andE₂
      simp only [inst2, Syn.subst_var, Matrix.cons_val_one, Syn.shift, ConciseIPRA.PTm.subst_zero,
        ConciseIPRA.PTm.subst_succ]
      exact congrAdd (.eqRefl _) (Common.mul_one_right _).eqSymm)))
  exact .andI
    (le_congr (.eqRefl _) ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)) lo)
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _)
      ((congrMul (.eqRefl _) (sum_const_param N one)).eqTrans
        (congrMul (.eqRefl _) (Common.mul_one_right _)))) hi)

/-- The fixed Z1 cutoff. -/
abbrev realOneCutoff (q : PTm k) : PTm k := num 64 * (q * q)

/-- A sufficient dyadic precision, (12 + 3(1+\lfloor\log_2 q
floor)). -/
abbrev realOnePrecision (q : PTm k) : PTm k :=
  let L := succ (blog q)
  (num 6 + num 6) + (L + (L + L))

/-- At this precision rounding at most one unit per term contributes at most
(1/(64q)) to the error of the signed table at the fixed cutoff. -/
theorem real_one_precision (q : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 64 * q * realOneCutoff q) (pw two (realOnePrecision q)) := by
  let L := succ (blog q)
  let P := pw two L
  have hq' := Common.pos_of_one_le hq
  have h : Γ ⊢[PRAAx] le q P := le_of_lt
    (lt_congr hq'.eqSymm (congrAp2 powF (congrSucc (congrAp1 logCode hq').eqSymm) (.eqRefl _))
      (lt_blog (pred q)))
  have h6 : Γ ⊢[PRAAx] pw two (num 6) ≐ num 64 := pw_numeral 2 6
  have h12 := (pw_add (Γ := Γ) two (num 6) (num 6)).eqTrans (congrMul h6 h6)
  have h3 : Γ ⊢[PRAAx] pw two (L + (L + L)) ≐ P * (P * P) :=
    (pw_add two L (L + L)).eqTrans (congrMul (.eqRefl _) (pw_add two L L))
  have scale := (pw_add (Γ := Γ) two (num 6 + num 6) (L + (L + L))).eqTrans (congrMul h12 h3)
  exact le_congr (by dsimp only [realOneCutoff]; ipra_ring) scale.eqSymm
    (mul_le_mul_left (num 64 * num 64) (Common.mul_le_mul h (Common.mul_le_mul h h)))

/-- The signed table value agrees with the finite reciprocal value
within (N/2^K). The comparison uses only natural numbers after clearing
(N!) and (2^K). -/
theorem real_one_table_rounding (χp χm : PTm 2) {N q K t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hup : Γ ⊢[PRAAx] charCarriesUnits χp q t) (hum : Γ ⊢[PRAAx] charCarriesUnits χm q t) :
    let T := (reciprocalCharacter χp χm).sum N (pairT N (pairT q t))
    let U := realOneTable χp χm N q K t
    let F := fact N
    let D := pw two K
    Γ ⊢[PRAAx] le (absd (F * U.pos + D * T.neg) (D * T.pos + F * U.neg)) (F * N) := by
  let T := (reciprocalCharacter χp χm).sum N (pairT N (pairT q t))
  let U := realOneTable χp χm N q K t
  let F := fact N
  let D := pw two K
  let A := F * U.pos + D * T.neg
  let B := D * T.pos + F * U.neg
  have hswap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χm (var 0) (Syn.shift t) + inst2 χp (var 0) (Syn.shift t)) one) :=
    .allI (.impI (le_congr (add_comm _ _) (.eqRefl _) (Prf.impE hb.allOpen.wk Prf.hyp0)))
  have hp := row_rounding χp χm (K := K) (N := N) hq hb hup
  have hm := row_rounding χm χp (K := K) (N := N) hq hswap hum
  have eP := Prf.andE₁ (tab_eval rwG χp χm (N := N) (y := oneWeightParam K) (t := t) hq)
  have eM := Prf.andE₂ (tab_eval rwG χp χm (N := N) (y := oneWeightParam K) (t := t) hq)
  have p := congrMul (.eqRefl F) eP
  have m := congrMul (.eqRefl F) eM
  refine AbsDiff.absd_le ?_ ?_
  · have e : Γ ⊢[PRAAx] D * T.pos + (F * U.neg + F * N) ≐ B + F * N := by
      dsimp only [B]
      ipra_ring
    exact le_congr (congrAdd p.eqSymm (.eqRefl _)) ((congrAdd (.eqRefl _) (congrAdd m.eqSymm (.eqRefl _))).eqTrans e)
      (add_le_add₂ hp.andE₁ hm.andE₂)
  · have e : Γ ⊢[PRAAx] (F * U.pos + F * N) + D * T.neg ≐ A + F * N := by
      dsimp only [A]
      ipra_ring
    exact le_congr (congrAdd (.eqRefl _) m.eqSymm) ((congrAdd (congrAdd p.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans e)
      (add_le_add₂ hp.andE₂ hm.andE₁)

/-- Carry an exact reciprocal margin of (3/(8q)) through the rounding
comparison when the dyadic precision spends at most (1/(64q)). -/
private theorem rounded_margin (q N K : PTm k) (T U : ZT k)
    (hT : Γ ⊢[PRAAx] le (num 3 * fact N + num 8 * q * T.neg) (num 8 * q * T.pos))
    (hR : Γ ⊢[PRAAx] le
      (absd (fact N * U.pos + pw two K * T.neg) (pw two K * T.pos + fact N * U.neg)) (fact N * N))
    (hK : Γ ⊢[PRAAx] le (num 64 * q * N) (pw two K)) :
    Γ ⊢[PRAAx] le (num 23 * pw two K + num 64 * q * U.neg) (num 64 * q * U.pos) := by
  let F := fact N
  let D := pw two K
  let A := F * U.pos + D * T.neg
  let B := D * T.pos + F * U.neg
  let L := num 23 * D + num 64 * q * U.neg
  let R := num 64 * q * U.pos
  have h := le_trans (AbsDiff.le_absd_r A B) (add_le_add_left A hR)
  have eT := natEq (eq_add_of_le hT)
  have eR := natEq (eq_add_of_le h)
  have eK := natEq (eq_add_of_le hK)
  have e : Γ ⊢[PRAAx] F * R ≐ F * L +
      (num 8 * D * monus (num 8 * q * T.pos) (num 3 * F + num 8 * q * T.neg) +
        num 64 * q * monus (A + F * N) B + F * monus D (num 64 * q * N)) := by
    ipra_lc [A, B, F, D, L, R] 8 * 𝔞 D * eT + 64 * 𝔞 q * eR + 𝔞 F * eK
  exact le_cancel_pos (Primes.fact_pos N) (le_of_eq_add e)

/-- Transfer a checked exact reciprocal margin directly to the compiled signed
table, using the fixed cutoff and the proved sufficient dyadic precision. -/
theorem real_one_table_margin_from_exact (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hup : Γ ⊢[PRAAx] charCarriesUnits χp q t) (hum : Γ ⊢[PRAAx] charCarriesUnits χm q t)
    (hT : let N := realOneCutoff q
      let T := (reciprocalCharacter χp χm).sum N (pairT N (pairT q t))
      Γ ⊢[PRAAx] le (num 3 * fact N + num 8 * q * T.neg) (num 8 * q * T.pos)) :
    let K := realOnePrecision q
    let U := realOneTable χp χm (realOneCutoff q) q K t
    Γ ⊢[PRAAx] le (num 23 * pw two K + num 64 * q * U.neg) (num 64 * q * U.pos) :=
  rounded_margin q (realOneCutoff q) (realOnePrecision q) _ _ hT
    (real_one_table_rounding χp χm hq hb hup hum) (real_one_precision q hq)

/-- The fixed evaluator cutoff is beyond the minimum cutoff of quadratic smoothing. -/
theorem real_one_cutoff_ge (q : PTm k) :
    Γ ⊢[PRAAx] le (num 4 * (q * q)) (realOneCutoff q) :=
  mul_le_mul_right (q * q) (le_of_eq_add (d := num 60) (by ipra_ring))

/-- The same-precision tail budget (2q w_{N+1}/2^K) is at most (2/(64q))
at the fixed cutoff. The receiver allows (4/(64q)) for the tail. -/
theorem real_one_tail_budget (q K : PTm k) :
    Γ ⊢[PRAAx] le
      (num 64 * q * (two * q * rootWeight K one one (succ (realOneCutoff q))))
      (two * pw two K) := by
  let N := realOneCutoff q
  let W := rootWeight K one one (succ N)
  let D := pw two K
  have hw := root_weight_at_one (Γ := Γ) K N
  have h := le_congr (congrMul (.eqRefl _) hw.eqSymm) (.eqRefl _)
    (Division.mul_quo_le (x := D) (Common.succ_pos N))
  have h' := le_trans (mul_le_mul_right W (le_succ_self N)) h
  exact le_congr (by dsimp only [N, realOneCutoff]; ipra_ring) (.eqRefl _)
    (mul_le_mul_left two h')

/-- At the fixed Z1 cutoff and precision, the compiled signed table has value
at least (23/(64q)). This leaves (18/(64q)) after subtracting the
receiver's full enclosure radius (5/(64q)). -/
theorem real_one_table_margin (χp χm : PTm 2) {u q t : PTm k}
    (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t) (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hup : Γ ⊢[PRAAx] charCarriesUnits χp q t) (hum : Γ ⊢[PRAAx] charCarriesUnits χm q t)
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one) (h1M : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (huq : Γ ⊢[PRAAx] lt u q)
    (huP : Γ ⊢[PRAAx] inst2 χp u t ≐ zero) (huM : Γ ⊢[PRAAx] inst2 χm u t ≐ one) :
    let K := realOnePrecision q
    let U := realOneTable χp χm (realOneCutoff q) q K t
    Γ ⊢[PRAAx] le (num 23 * pw two K + num 64 * q * U.neg) (num 64 * q * U.pos) := by
  have hT := real_char_finite_reciprocal_margin χp χm hq hp hm hb h1P h1M hu huq huP huM (real_one_cutoff_ge q)
  exact real_one_table_margin_from_exact χp χm (le_trans Common.one_le_two hq) hb hup hum hT

end LeanProofs.IPRA.AnalyticNumberTheory.GRH

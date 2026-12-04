import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.LiteralRatioBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.WeightedWindow
import IPRADerivations.DiophantineNumberTheory.GcdNormalize
import IPRADerivations.Core.SumOrder

/-!
# Dyadic weights of the actual cutoff comparator

The fixed-scale lower and upper tables use the retained prime-power
rows and their exact gcd exponents. Their finite sums enclose the power
of the literal comparator. Comparisons of these sums give the raw ratios
needed by the object-level GRH endpoint.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorDyadicWeights

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open PrimePowerComparator (gcdRow gcdFactor gcd_row_at)
open PrimePowerComparatorTailBounds (gcd_weight_le)
open PrimePowerCutoffTable (cutoffTable retainedIndices retainedCount cutoff_retained cutoff_table_row
  baseAt powerAt row shift_cutoffTable shift_retainedCount)
open LiteralRatioBudget (comparatorAt comparatorPrice comparatorForward comparatorBackward
  grh_of_large_comparator_ratios)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightBody (upper : Bool) : PTm 2 :=
  let z := var 1
  let r := entry (fstT (sndT z)) (var 0)
  let b := blog (pw (fstT r) (fstT z))
  let c := if upper then succ b else b
  gcd (sndT (sndT z)) (monus (sndT r) one) * c

def comparatorWeight (upper : Bool) (D m y : PTm n) : PTm n :=
  ap2 (sumF (weightBody upper)) (retainedCount y) (pairT D (pairT (cutoffTable y) m))

private theorem weight_body_at (upper : Bool) (D R m i : PTm n) :
    let r := entry R i
    let b := blog (pw (fstT r) D)
    let c := if upper then succ b else b
    Γ ⊢[PRAAx] inst2 (weightBody upper) i (pairT D (pairT R m)) ≐
      gcd m (monus (sndT r) one) * c := by
  let x := pairT D (pairT R m)
  have h := snd_pair (Γ := Γ) D (pairT R m)
  have hD := fst_pair (Γ := Γ) D (pairT R m)
  have hR := (congrFst h).eqTrans (fst_pair R m)
  have hm := (congrSnd h).eqTrans (snd_pair R m)
  have hr : Γ ⊢[PRAAx] entry (fstT (sndT x)) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [hR, .eqRefl i]
  have hg := congrGcd hm (congrMonus (congrSnd hr) (.eqRefl one))
  have hb := congrAp1 Riemann.PacketLanguage.logCode (congrAp2 powF hD (congrFst hr))
  cases upper
  · simpa only [weightBody, inst2, Bool.false_eq_true, ↓reduceIte, blog, pw, gcd,
      subst_ap1, subst_ap2, subst_ex2, subst_fstT, subst_sndT, subst_entry, Syn.subst_var,
      PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] using congrMul hg hb
  · simpa only [weightBody, inst2, ↓reduceIte, blog, pw, gcd,
      subst_ap1, subst_ap2, subst_ex2, subst_fstT, subst_sndT, subst_entry, Syn.subst_var,
      PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] using congrMul hg (congrSucc hb)

/-- The lower weight code, with its original row and scale parameter. -/
abbrev lowerWeightBody : PTm 2 := weightBody false

/-- A lower comparator row contributes its exact gcd exponent times the dyadic floor. -/
theorem lower_weight_body_at (D R m i : PTm n) :
    let r := entry R i
    Γ ⊢[PRAAx] inst2 lowerWeightBody i (pairT D (pairT R m)) ≐
      gcd m (monus (sndT r) one)*blog (pw (fstT r) D) :=
  weight_body_at false D R m i

private theorem dyadic_cell (D m y i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedCount y)) :
    let R := cutoffTable y
    let x := pairT D (pairT R m)
    let X := pw (inst2 gcdRow i (pairT R m)) D
    Γ ⊢[PRAAx] le (pw (num 2) (inst2 (weightBody false) i x)) X ⋏
      le X (pw (num 2) (inst2 (weightBody true) i x)) := by
  let R := cutoffTable y
  let a := entry R i
  let p := fstT a
  let e := gcd m (monus (sndT a) one)
  let X := pw p D
  let b := blog X
  have hrow := cutoff_table_row y i hi
  have readP : Γ ⊢[PRAAx] p ≐ baseAt y (entry (retainedIndices y) i) := by
    exact (congrFst hrow).eqTrans (fst_pair _ _)
  have hp : Γ ⊢[PRAAx] le one p :=
    le_trans le_one_two (le_congr (.eqRefl _) readP.eqSymm (cutoff_retained y i hi).andE₁.andE₁)
  have f : Γ ⊢[PRAAx] pw (inst2 gcdRow i (pairT R m)) D ≐ pw X e := by
    exact ((congrAp2 powF (.eqRefl D) (gcd_row_at i R m)).eqTrans (pw_pow p e D)).eqTrans
      ((congrAp2 powF (mul_comm e D) (.eqRefl p)).eqTrans (pw_pow p D e).eqSymm)
  have power {r t : PTm n} (h : Γ ⊢[PRAAx] r ≐ e*t) :
      Γ ⊢[PRAAx] pw (num 2) r ≐ pw (pw (num 2) t) e :=
    ((congrAp2 powF h (.eqRefl _)).eqTrans
      (congrAp2 powF (mul_comm e t) (.eqRefl _))).eqTrans (pw_pow _ _ _).eqSymm
  have lo := power (weight_body_at (Γ := Γ) false D R m i)
  have up := power (weight_body_at (Γ := Γ) true D R m i)
  have lower : Γ ⊢[PRAAx] le (pw (num 2) b) X :=
    blog_le_of_succ (Common.pos_of_one_le (pw_one_le hp D))
  exact .andI (le_congr lo.eqSymm f.eqSymm (pw_le_pw e lower))
    (le_congr f.eqSymm up.eqSymm (pw_le_pw e (le_of_lt (lt_blog_all X))))

private theorem product_dyadic_bounds (body lo up : PTm 2) (N D x v : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (le (pw (num 2) (inst2 lo (var 0) (Syn.shift v))) (pw (inst2 body (var 0) (Syn.shift x)) (Syn.shift D)) ⋏
        le (pw (inst2 body (var 0) (Syn.shift x)) (Syn.shift D)) (pw (num 2) (inst2 up (var 0) (Syn.shift v)))))) :
    let A := ap2 (prodF body) N x
    Γ ⊢[PRAAx] le (pw (num 2) (ap2 (sumF lo) N v)) (pw A D) ⋏
      le (pw A D) (pw (num 2) (ap2 (sumF up) N v)) := by
  let I : Fm PTm (n+1) :=
    le (pw (num 2) (ap2 (sumF lo) (var 0) (Syn.shift v)))
      (pw (ap2 (prodF body) (var 0) (Syn.shift x)) (Syn.shift D)) ⋏
    le (pw (ap2 (prodF body) (var 0) (Syn.shift x)) (Syn.shift D))
      (pw (num 2) (ap2 (sumF up) (var 0) (Syn.shift v)))
  suffices hI : Γ ⊢[PRAAx] I.subst (Syn.inst N) by
    simpa only [I, Fm.subst_and, subst_le, pw, subst_ap2, PTm.subst_num,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hI
  refine qfIndUpTo N (P := I) ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
  · simp only [I, Fm.subst_and, subst_le, pw, subst_ap2, PTm.subst_num,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have p0 := (congrAp2 powF (.eqRefl D) (prod_zero (Γ := Γ) body x)).eqTrans (pw_base_one D)
    have s0 (f : PTm 2) : Γ ⊢[PRAAx] pw (num 2) (ap2 (sumF f) zero v) ≐ one :=
      (congrAp2 powF (sum_zero f v) (.eqRefl _)).eqTrans (pw_zero _)
    exact .andI (le_congr (s0 lo).eqSymm p0.eqSymm (le_refl _))
      (le_congr p0.eqSymm (s0 up).eqSymm (le_refl _))
  · simp only [I, Fm.subst_and, subst_le, pw, subst_ap2, PTm.subst_num,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (Syn.shift N) :: I :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] I := Prf.hyp1
    have point := Prf.impE (h.allOpen.wk.wk : Δ ⊢[PRAAx] _) Prf.hyp0
    have pstep := (congrAp2 powF (.eqRefl (Syn.shift D))
      (prod_succ (Γ := Δ) body (var 0) (Syn.shift x))).eqTrans (pw_mul_bases _ _ _)
    have sstep (f : PTm 2) : Δ ⊢[PRAAx]
        pw (num 2) (ap2 (sumF f) (succ (var 0)) (Syn.shift v)) ≐
          pw (num 2) (ap2 (sumF f) (var 0) (Syn.shift v)) *
            pw (num 2) (inst2 f (var 0) (Syn.shift v)) :=
      (congrAp2 powF (sum_succ' f (var 0) (Syn.shift v)) (.eqRefl _)).eqTrans (pw_add _ _ _)
    exact .andI
      (le_congr (sstep lo).eqSymm pstep.eqSymm (Common.mul_le_mul ih.andE₁ point.andE₁))
      (le_congr pstep.eqSymm (sstep up).eqSymm (Common.mul_le_mul ih.andE₂ point.andE₂))

/-- The weighted finite tables enclose the scaled product of the actual cutoff comparator. -/
theorem comparator_weight_bounds (D m y : PTm n) :
    Γ ⊢[PRAAx] le (pw (num 2) (comparatorWeight false D m y)) (pw (comparatorAt m y) D) ⋏
      le (pw (comparatorAt m y) D) (pw (num 2) (comparatorWeight true D m y)) := by
  unfold comparatorWeight comparatorAt PrimePowerComparator.comparatorProduct
  refine product_dyadic_bounds gcdRow (weightBody false) (weightBody true)
    (retainedCount y) D (pairT (cutoffTable y) m) (pairT D (pairT (cutoffTable y) m)) ?_
  simp only [shift_pairT, shift_cutoffTable, shift_retainedCount]
  exact .allI (.impI (dyadic_cell (Syn.shift D) (Syn.shift m) (Syn.shift y) (var 0) Prf.hyp0))

/-- The two signed comparisons of the actual finite comparator tables
at a common dyadic scale. -/
abbrev comparatorWeightGap (D : PTm 2) : Fm PTm 2 :=
  let m := degreeTm (var 1)
  let y := cutoffTm (var 0)
  let r := comparatorPrice (var 1) (var 0)
  let lo₁ := comparatorWeight false D m y
  let up₁ := comparatorWeight true D m y
  let lo₂ := comparatorWeight false D m (num 2*y)
  let up₂ := comparatorWeight true D m (num 2*y)
  le (D+up₂) (lo₁+lo₁+r*D) ⋏ le (up₁+up₁) (lo₂+r*D)

/-- The two finite weight comparisons imply both literal comparator ratios. -/
theorem comparator_ratios_of_weight_gap {Δ : List (Fm PTm 2)} {D : PTm 2}
    (hD : Δ ⊢[PRAAx] le one D) (h : Δ ⊢[PRAAx] comparatorWeightGap D) :
    Δ ⊢[PRAAx] comparatorForward ⋏ comparatorBackward := by
  let m := degreeTm (var 1 : PTm 2)
  let y := cutoffTm (var 0 : PTm 2)
  let A := comparatorAt m y
  let B := comparatorAt m (num 2*y)
  have lo := comparator_weight_bounds (Γ := Δ) D m y
  have hi := comparator_weight_bounds (Γ := Δ) D m (num 2*y)
  have square := (pw_mul_bases (Γ := Δ) A A D).eqSymm
  have twice := le_congr (pw_mul_bases (Γ := Δ) (num 2) B D).eqSymm (pw_add _ _ _).eqSymm
    (mul_le_mul_left (pw (num 2) D) hi.andE₂)
  have lower := le_congr (pw_add _ _ _).eqSymm square (Common.mul_le_mul lo.andE₁ lo.andE₁)
  have upper := le_congr square (pw_add _ _ _).eqSymm (Common.mul_le_mul lo.andE₂ lo.andE₂)
  exact .andI (ratio_of_weight_bounds hD twice lower h.andE₁)
    (ratio_of_weight_bounds hD upper hi.andE₁ h.andE₂)

/-- At a positive dyadic scale the finite comparison above both
elementary cutoffs suffices for the compiled GRH sentence. -/
theorem grh_of_comparator_weight_gap {D : PTm 2}
    (hD : ([] : List (Fm PTm 2)) ⊢[PRAAx] le one D)
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx]
      (largeRange ⋏ sieveLargeRange) ⟶ comparatorWeightGap D) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  let Δ := [largeRange ⋏ sieveLargeRange]
  have ranges : Δ ⊢[PRAAx] largeRange ⋏ sieveLargeRange := Prf.hyp0
  have ratios := comparator_ratios_of_weight_gap hD.wk (.impE h.wk ranges)
  exact grh_of_large_comparator_ratios (.impI ratios.andE₁) (.impI ratios.andE₂)

private def degreeBody : PTm 2 :=
  let z := var 1
  let r := entry (fstT (sndT z)) (var 0)
  gcd (sndT (sndT z)) (monus (sndT r) one)

private theorem degree_body_at (D R m i : PTm n) :
    Γ ⊢[PRAAx] inst2 degreeBody i (pairT D (pairT R m)) ≐ gcd m (monus (sndT (entry R i)) one) := by
  have h := snd_pair (Γ := Γ) D (pairT R m)
  have hR := (congrFst h).eqTrans (fst_pair R m)
  have hm := (congrSnd h).eqTrans (snd_pair R m)
  have hr : Γ ⊢[PRAAx] entry (fstT (sndT (pairT D (pairT R m)))) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [hR, .eqRefl i]
  simpa only [degreeBody, inst2, gcd, subst_ex2, subst_fstT, subst_sndT, subst_entry, Syn.subst_var,
    PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] using congrGcd hm (congrMonus (congrSnd hr) (.eqRefl one))

/-- The gap between the upper and lower table sums is bounded by the
total allowed gcd degree of all retained rows. -/
theorem comparator_weight_rounding (D m y : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (comparatorWeight true D m y)
      (comparatorWeight false D m y+retainedCount y*m) := by
  let N := retainedCount y
  let R := cutoffTable y
  let x := pairT D (pairT R m)
  have pair :
      Γ ⊢[PRAAx] comparatorWeight true D m y ≐
        comparatorWeight false D m y+ap2 (sumF degreeBody) N x := by
    refine (sum_congr_bounded (weightBody true) (weightBody false+degreeBody) x x N ?_).eqTrans
      (sum_add (weightBody false) degreeBody N x)
    refine .allI (.impI ?_)
    change _ ⊢[PRAAx] _ ≐ inst2 (addBody (weightBody false) degreeBody) (var 0) (Syn.shift x)
    rw [inst2_addBody]
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have rd := weight_body_at (Γ := Δ) true (Syn.shift D) (Syn.shift R) (Syn.shift m) (var 0)
    have low := weight_body_at (Γ := Δ) false (Syn.shift D) (Syn.shift R) (Syn.shift m) (var 0)
    have e := degree_body_at (Γ := Δ) (Syn.shift D) (Syn.shift R) (Syn.shift m) (var 0)
    rw [show Syn.shift x = pairT (Syn.shift D) (pairT (Syn.shift R) (Syn.shift m)) from by
      simp only [x, shift_pairT]]
    exact rd.eqTrans ((mul_succ _ _).eqTrans (congrAdd low.eqSymm e.eqSymm))
  have bound : Γ ⊢[PRAAx] le (ap2 (sumF degreeBody) N x) (N*m) := by
    refine sum_le_uniform_bound degreeBody (.allI (.impI ?_))
    rw [show Syn.shift x = pairT (Syn.shift D) (pairT (Syn.shift R) (Syn.shift m)) from by
      simp only [x, shift_pairT]]
    exact le_congr (degree_body_at _ _ _ _).eqSymm (.eqRefl _)
      (gcd_weight_le _ _ (Order.shift_one_le hm).wk)
  exact le_congr pair.eqSymm (.eqRefl _) (add_le_add_left _ bound)

/-- A positive dyadic precision that pays the rounding at both cutoffs
using the actual retained row counts. -/
def comparatorWeightPrecision : PTm 2 :=
  let m := degreeTm (var 1)
  let y := cutoffTm (var 0)
  succ (num 2*m*(retainedCount y+retainedCount (num 2*y)))

/-- Both signed floor comparisons with a two-unit reserve in the
raw comparator price. -/
abbrev comparatorFloorGap : Fm PTm 2 :=
  let m := degreeTm (var 1)
  let y := cutoffTm (var 0)
  let D := comparatorWeightPrecision
  let r := monus (comparatorPrice (var 1) (var 0)) (num 2)
  let a := comparatorWeight false D m y
  let b := comparatorWeight false D m (num 2*y)
  le b (a+a+r*D) ⋏ le (a+a) (b+r*D)

/-- The explicit two-unit reserve pays the scaled rounding and the
forward ratio's factor of two. -/
theorem comparator_weight_gap_of_floor_gap {Δ : List (Fm PTm 2)}
    (h : Δ ⊢[PRAAx] comparatorFloorGap) :
    Δ ⊢[PRAAx] comparatorWeightGap comparatorWeightPrecision := by
  let m := degreeTm (var 1 : PTm 2)
  let y := cutoffTm (var 0 : PTm 2)
  let D := comparatorWeightPrecision
  let Q : PTm 2 := comparatorPrice (var 1) (var 0)
  let r := monus Q (num 2)
  let L := retainedCount y
  let H := retainedCount (num 2*y)
  let lo := comparatorWeight false D m y
  let hi := comparatorWeight false D m (num 2*y)
  let loUp := comparatorWeight true D m y
  let hiUp := comparatorWeight true D m (num 2*y)
  have hm : Δ ⊢[PRAAx] le one m := degree_one_le _
  have q2 : Δ ⊢[PRAAx] le (num 2) Q := by
    unfold Q comparatorPrice
    exact le_add_left _ _
  have eq : Δ ⊢[PRAAx] Q ≐ r+num 2 := by
    exact (eq_add_of_le q2).eqTrans (add_comm _ _)
  have hL : Δ ⊢[PRAAx] le (num 2*(L*m)) D := by
    change Δ ⊢[PRAAx] le (num 2*(L*m)) (succ (num 2*m*(L+H)))
    ipra_le 1 + 2 * 𝔞 m * 𝔞 H
  have hH : Δ ⊢[PRAAx] le (H*m) D := by
    change Δ ⊢[PRAAx] le (H*m) (succ (num 2*m*(L+H)))
    ipra_le 1 + 2 * 𝔞 m * 𝔞 L + 𝔞 m * 𝔞 H
  have cLo : Δ ⊢[PRAAx] le loUp (lo+L*m) := comparator_weight_rounding D m y hm
  have cHi : Δ ⊢[PRAAx] le hiUp (hi+H*m) := comparator_weight_rounding D m (num 2*y) hm
  have forward : Δ ⊢[PRAAx] le (D+hiUp) (lo+lo+(r+num 2)*D) := by
    have hf : Δ ⊢[PRAAx] le hi (lo+lo+r*D) := h.andE₁
    ipra_le sl hf + sl cHi + sl hH
  have backward : Δ ⊢[PRAAx] le (loUp+loUp) (hi+(r+num 2)*D) := by
    have hb : Δ ⊢[PRAAx] le (lo+lo) (hi+r*D) := h.andE₂
    ipra_le sl hb + 2 * sl cLo + sl hL + 𝔞 D
  exact .andI
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul eq.eqSymm (.eqRefl _))) forward)
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul eq.eqSymm (.eqRefl _))) backward)

/-- The closed GRH judgment reduces to the two finite floor comparisons.
The scale and rounding reserve are computed from the actual input. -/
theorem grh_of_comparator_floor_gap
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx]
      (largeRange ⋏ sieveLargeRange) ⟶ comparatorFloorGap) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_comparator_weight_gap (D := comparatorWeightPrecision) (Common.one_le_succ _)
  exact .impI (comparator_weight_gap_of_floor_gap (.impE h.wk Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorDyadicWeights

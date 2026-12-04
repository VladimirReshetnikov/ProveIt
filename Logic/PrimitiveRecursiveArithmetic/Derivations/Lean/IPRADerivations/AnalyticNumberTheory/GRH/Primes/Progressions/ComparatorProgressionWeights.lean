import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorDyadicWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicProgression

/-!
# Divisor progression sums of the actual comparator weights

Apply the iPRA gcd–totient identity to each retained row, then exchange
the two finite sums. Each divisor column is the dyadic prime-base
weight restricted to its exact prime-power progression.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorProgressionWeights

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ComparatorDyadicWeights (lowerWeightBody lower_weight_body_at comparatorWeight comparatorWeightPrecision
  grh_of_comparator_floor_gap)
open PrimePowerComparator (divisorWeight subst_divisorWeight)
open PrimePowerCutoffTable (cutoffTable retainedCount shift_retainedCount shift_cutoffTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Dyadic logarithm of a prime base admitted by the residue class of
the retained prime-power integer. -/
def progressionBody : PTm 2 :=
  let z := var 1
  let row := entry (fstT (sndT z)) (var 0)
  blog (pw (fstT row) (fstT z)) *
    eqb (rem (monus (sndT row) one) (sndT (sndT z))) zero

/-- Sum the dyadic weights of prime powers congruent to one modulo the divisor. -/
def progressionWeight (D y r : PTm n) : PTm n :=
  ap2 (sumF progressionBody) (retainedCount y) (pairT D (pairT (cutoffTable y) r))

/-- Parameter `z` packs the precision, exact table and degree. -/
private def matrixBody : PTm 3 :=
  let z := var 2
  let row := entry (fstT (sndT z)) (var 0)
  let i := var 1
  (blog (pw (fstT row) (fstT z)) * eqb (rem (monus (sndT row) one) i) zero) *
    divisorWeight (sndT (sndT z)) i

/-- Read the dyadic weight and exact residue test at a retained-row index. -/
theorem progression_body_at (i D R r : PTm n) :
    Γ ⊢[PRAAx] inst2 progressionBody i (pairT D (pairT R r)) ≐
      blog (pw (fstT (entry R i)) D) * eqb (rem (monus (sndT (entry R i)) one) r) zero := by
  have h := snd_pair (Γ := Γ) D (pairT R r)
  have T := (congrFst h).eqTrans (fst_pair R r)
  have rEq := (congrSnd h).eqTrans (snd_pair R r)
  have DEq := fst_pair (Γ := Γ) D (pairT R r)
  simp only [progressionBody, inst2, blog, pw, rem, subst_ap1, subst_ap2, subst_eqb, subst_entry,
    subst_fstT, subst_sndT, PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have rowEq : Γ ⊢[PRAAx] entry (fstT (sndT (pairT D (pairT R r)))) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [T, .eqRefl i]
  have hlog := congrAp1 Riemann.PacketLanguage.logCode (congrAp2 powF DEq (congrFst rowEq))
  have hbit : Γ ⊢[PRAAx] eqb (rem (monus (sndT (entry (fstT (sndT (pairT D (pairT R r)))) i)) one)
      (sndT (sndT (pairT D (pairT R r))))) zero ≐ eqb (rem (monus (sndT (entry R i)) one) r) zero := by
    ipra_congr (eqb (rem (monus (var 0) one) (var 1)) zero : PTm 2) with [congrSnd rowEq, rEq]
  exact congrMul hlog hbit

private theorem matrix_cell_at (i r D R m : PTm n) :
    Γ ⊢[PRAAx] inst3 matrixBody i r (pairT D (pairT R m)) ≐
      (blog (pw (fstT (entry R i)) D) * eqb (rem (monus (sndT (entry R i)) one) r) zero) *
        divisorWeight m r := by
  have h := snd_pair (Γ := Γ) D (pairT R m)
  have T := (congrFst h).eqTrans (fst_pair R m)
  have M := (congrSnd h).eqTrans (snd_pair R m)
  have DEq := fst_pair (Γ := Γ) D (pairT R m)
  simp only [matrixBody, inst3, blog, pw, rem, subst_ap1, subst_ap2, subst_eqb,
    subst_divisorWeight, subst_entry, subst_fstT, subst_sndT, PTm.subst_mul, PTm.subst_monus,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have rowEq : Γ ⊢[PRAAx] entry (fstT (sndT (pairT D (pairT R m)))) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [T, .eqRefl i]
  have hlog := congrAp1 Riemann.PacketLanguage.logCode (congrAp2 powF DEq (congrFst rowEq))
  have hbit : Γ ⊢[PRAAx] eqb (rem (monus (sndT (entry (fstT (sndT (pairT D (pairT R m)))) i)) one) r) zero ≐
      eqb (rem (monus (sndT (entry R i)) one) r) zero := by
    ipra_congr (eqb (rem (monus (var 0) one) (var 1)) zero : PTm 2) with [congrSnd rowEq, .eqRefl r]
  have hw : Γ ⊢[PRAAx] divisorWeight (sndT (sndT (pairT D (pairT R m)))) r ≐ divisorWeight m r := by
    ipra_congr (divisorWeight (var 0) (var 1) : PTm 2) with [M, .eqRefl r] using [subst_divisorWeight]
  exact congrMul (congrMul hlog hbit) hw

private theorem matrix_row (i D R m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] inst2 (oB matrixBody) i (pairT (succ m) (pairT D (pairT R m))) ≐
      inst2 lowerWeightBody i (pairT D (pairT R m)) := by
  let a := monus (sndT (entry R i)) one
  let b := blog (pw (fstT (entry R i)) D)
  have total : Γ ⊢[PRAAx] ap2 (sumF (rowB matrixBody)) (succ m) (pairT i (pairT D (pairT R m))) ≐
      b*ap2 (sumF GcdPhiSum.gB) (succ m) (pairT m a) := by
    refine sum_scale_bounded _ _ _ _ _ _ (.allI (.impI ?_))
    rw [shift_pairT, shift_pairT, shift_pairT, inst2_rowB]
    let I := Syn.shift i
    let T := Syn.shift R
    let D' := Syn.shift D
    let m' := Syn.shift m
    let r : PTm (n+1) := var 0
    let x := pairT D' (pairT T m')
    let a' := monus (sndT (entry T I)) one
    let b' := blog (pw (fstT (entry T I)) D')
    have ep : Syn.shift b = b' := by
      simp only [b, b', I, T, D', Syn.shift, blog, pw, subst_entry, subst_fstT, subst_ap1, subst_ap2]
    have ea : Syn.shift a = a' := by
      simp only [a, a', I, T, Syn.shift, subst_entry, subst_sndT, PTm.subst_monus,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]
    rw [ep,shift_pairT m a,ea]
    let Δ := lt r (Syn.shift (succ m)) :: Γ.map Fm.shift
    have data : Δ ⊢[PRAAx] inst3 matrixBody (fstT (pairT I (pairT D' (pairT T m')))) r
        (sndT (pairT I (pairT D' (pairT T m')))) ≐ inst3 matrixBody I r x :=
      congrInst3 matrixBody (fst_pair _ _) (.eqRefl _) (snd_pair _ _)
    have ar : Δ ⊢[PRAAx] (b' * eqb (rem a' r) zero) * divisorWeight m' r ≐
        b' * inst2 GcdPhiSum.gB r (pairT m' a') := by
      refine (show Δ ⊢[PRAAx] (b' * eqb (rem a' r) zero) * divisorWeight m' r ≐
        b' * ((eqb (rem m' r) zero * eqb (rem a' r) zero) * AnalyticNumberTheory.Totient.phi r) from by
          unfold divisorWeight
          ipra_ring).eqTrans (congrMul (.eqRefl _) (GcdPhiSum.gB_at r m' a').eqSymm)
    exact data.eqTrans ((matrix_cell_at I r D' T m').eqTrans ar)
  exact (oB_at matrixBody i (succ m) (pairT D (pairT R m))).eqTrans
    (total.eqTrans ((congrMul (.eqRefl b) (GcdPhiSum.gcd_phi_sum (Common.pos_of_one_le hm) (le_refl m))).eqTrans
      ((mul_comm _ _).eqTrans (lower_weight_body_at D R m i).eqSymm)))

private def divisorBody : PTm 2 :=
  let x := var 1
  let m := sndT (sndT (sndT x))
  let state := pairT (fstT (sndT x)) (pairT (fstT (sndT (sndT x))) (var 0))
  divisorWeight m (var 0) * ap2 (sumF progressionBody) (fstT x) state

private theorem divisor_body_at (N D R m r : PTm n) :
    Γ ⊢[PRAAx] inst2 divisorBody r (pairT N (pairT D (pairT R m))) ≐
      divisorWeight m r * ap2 (sumF progressionBody) N (pairT D (pairT R r)) := by
  let x := pairT N (pairT D (pairT R m))
  have h := snd_pair (Γ := Γ) N (pairT D (pairT R m))
  have h' := (congrSnd h).eqTrans (snd_pair D (pairT R m))
  have mEq := (congrSnd h').eqTrans (snd_pair R m)
  have REq := (congrFst h').eqTrans (fst_pair R m)
  have DEq := (congrFst h).eqTrans (fst_pair D (pairT R m))
  have NEq := fst_pair (Γ := Γ) N (pairT D (pairT R m))
  simp only [divisorBody, inst2, subst_divisorWeight, subst_ap2, subst_pairT, subst_fstT,
    subst_sndT, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have c := congrAp2 (sumF progressionBody) NEq (congrPairT DEq (congrPairT REq (.eqRefl r)))
  have d : Γ ⊢[PRAAx] divisorWeight (sndT (sndT (sndT x))) r ≐ divisorWeight m r := by
    ipra_congr (divisorWeight (var 0) (var 1) : PTm 2) with [mEq,.eqRefl r] using [subst_divisorWeight]
  exact congrMul d c

private theorem matrix_column (N D R m r : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB matrixBody) r (pairT N (pairT D (pairT R m))) ≐
      inst2 divisorBody r (pairT N (pairT D (pairT R m))) := by
  refine (pB_at matrixBody r N (pairT D (pairT R m))).eqTrans ?_
  refine (sum_scale_bounded _ _ _ _ _ _ (.allI (.impI ?_))).eqTrans (divisor_body_at N D R m r).eqSymm
  simp only [shift_pairT, inst2_colB]
  let T := Syn.shift R
  let D' := Syn.shift D
  let m' := Syn.shift m
  let r' := Syn.shift r
  let x := pairT D' (pairT T m')
  let i : PTm (n+1) := var 0
  have shiftW : Syn.shift (divisorWeight m r) = divisorWeight m' r' := by
    simp only [Syn.shift, subst_divisorWeight, m', r']
  rw [shiftW]
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have data : Δ ⊢[PRAAx] inst3 matrixBody i (fstT (pairT r' x)) (sndT (pairT r' x)) ≐
      inst3 matrixBody i r' x := congrInst3 matrixBody (.eqRefl _) (fst_pair _ _) (snd_pair _ _)
  exact data.eqTrans ((matrix_cell_at i r' D' T m').eqTrans
    ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (progression_body_at i D' T r').eqSymm)))

/-- The divisor sum of totient-weighted progression terms over the actual retained rows. -/
def divisorProgressionWeight (D m y : PTm n) : PTm n :=
  ap2 (sumF divisorBody) (succ m) (pairT (retainedCount y) (pairT D (pairT (cutoffTable y) m)))

/-- Exchange the finite row and divisor sums inside iPRA. -/
theorem comparator_floor_eq_divisor_progressions (D m y : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] comparatorWeight false D m y ≐ divisorProgressionWeight D m y := by
  let N := retainedCount y
  let R := cutoffTable y
  let x := pairT D (pairT R m)
  unfold divisorProgressionWeight comparatorWeight
  refine (sum_congr_bounded lowerWeightBody (oB matrixBody) x (pairT (succ m) x) N ?_).eqTrans
    ((fubini matrixBody N (succ m) x).eqTrans (sum_congr_bounded _ _ _ _ _ ?_))
  · refine .allI (.impI ?_)
    simp only [x, shift_pairT, shift_succ'']
    exact (matrix_row _ _ _ _ (Order.shift_one_le hm).wk).eqSymm
  · refine .allI (.impI ?_)
    simp only [x, N, R, shift_pairT]
    exact matrix_column _ _ _ _ _

/-- Each term in the divisor sum is the actual progression sum times its
totient divisor weight. -/
theorem divisor_progression_term (D m y r : PTm n) :
    Γ ⊢[PRAAx] inst2 divisorBody r (pairT (retainedCount y) (pairT D (pairT (cutoffTable y) m))) ≐
      divisorWeight m r * progressionWeight D y r := divisor_body_at _ _ _ _ _

private theorem scale_divisor_weight {r m a b : PTm n}
    (h : Γ ⊢[PRAAx] dvd r m ⟶ le a b) :
    Γ ⊢[PRAAx] le (divisorWeight m r*a) (divisorWeight m r*b) := by
  refine .orE (eq_or_ne (rem m r) zero) (mul_le_mul_left _ (.impE h.wk Prf.hyp0)) ?_
  let Δ := neg (rem m r ≐ zero) :: Γ
  have z : Δ ⊢[PRAAx] divisorWeight m r ≐ zero := mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)
  exact le_congr (mul_eq_zero_of_left z).eqSymm (mul_eq_zero_of_left z).eqSymm (le_refl zero)

private theorem divisor_weight_comparison (D m x y a b C : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] Fm.all (dvd (var 0) (Syn.shift m) ⟶
      le (Syn.shift a * progressionWeight (Syn.shift D) (Syn.shift x) (var 0))
        (Syn.shift b * progressionWeight (Syn.shift D) (Syn.shift y) (var 0)+Syn.shift C))) :
    Γ ⊢[PRAAx] le (a*divisorProgressionWeight D m x)
      (b*divisorProgressionWeight D m y+C*m) := by
  let z := pairT D (pairT (cutoffTable x) m)
  let w := pairT D (pairT (cutoffTable y) m)
  have mass := AnalyticNumberTheory.SumPhi.sum_phi_at (Common.pos_of_one_le hm)
  have sum := sum_scaled_le_weighted_pair (Γ := Γ) divisorBody divisorBody
    AnalyticNumberTheory.SumPhi.dpB a b C (pairT (retainedCount x) z) (pairT (retainedCount y) w) m (succ m)
    (.allI (.impI (by
      simp only [z,w,shift_pairT,shift_retainedCount,shift_cutoffTable,shift_succ'',
        AnalyticNumberTheory.SumPhi.inst2_dp]
      let Δ := lt (var 0) (Syn.shift (succ m)) :: Γ.map Fm.shift
      let r : PTm (n+1) := var 0
      let W := divisorWeight (Syn.shift m) r
      let X := progressionWeight (Syn.shift D) (Syn.shift x) r
      let Y := progressionWeight (Syn.shift D) (Syn.shift y) r
      have rx := divisor_progression_term (Γ := Δ) (Syn.shift D) (Syn.shift m) (Syn.shift x) r
      have ry := divisor_progression_term (Γ := Δ) (Syn.shift D) (Syn.shift m) (Syn.shift y) r
      have ex : Δ ⊢[PRAAx] W*(Syn.shift a*X) ≐ Syn.shift a*(W*X) := by ipra_ring
      have ey : Δ ⊢[PRAAx] W*(Syn.shift b*Y+Syn.shift C) ≐
          Syn.shift b*(W*Y)+Syn.shift C*W := by ipra_ring
      exact le_congr (ex.eqTrans (congrMul (.eqRefl _) rx.eqSymm))
        (ey.eqTrans (congrAdd (congrMul (.eqRefl _) ry.eqSymm) (.eqRefl _)))
        (scale_divisor_weight h.allOpen.wk))))
  exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl _) mass)) sum

/-- The signed two-cutoff comparison for one divisor column. -/
abbrev progressionFloorGap (D y r C : PTm n) : Fm PTm n :=
  let a := progressionWeight D y r
  let b := progressionWeight D (num 2*y) r
  le b (num 2*a+C) ⋏ le (num 2*a) (b+C)

/-- The exact totient weights transfer signed bounds on every divisor
column to a bound on the actual comparator floor tables. -/
theorem comparator_floor_gap_of_divisors (D m y C : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] Fm.all (dvd (var 0) (Syn.shift m) ⟶
      progressionFloorGap (Syn.shift D) (Syn.shift y) (var 0) (Syn.shift C))) :
    let a := comparatorWeight false D m y
    let b := comparatorWeight false D m (num 2*y)
    Γ ⊢[PRAAx] le b (a+a+C*m) ⋏ le (a+a) (b+C*m) := by
  let X := num 2*y
  let a := comparatorWeight false D m y
  let b := comparatorWeight false D m X
  have hx : Syn.shift X = num 2*Syn.shift y := by
    simp only [X,Syn.shift,PTm.subst_mul,PTm.subst_num]
  have h1 : Syn.shift (one : PTm n) = one := by simp [Syn.shift]
  have h2 : Syn.shift (num 2 : PTm n) = num 2 := by simp [Syn.shift]
  have lo := comparator_floor_eq_divisor_progressions (Γ := Γ) D m y hm
  have hi := comparator_floor_eq_divisor_progressions (Γ := Γ) D m X hm
  have fw := divisor_weight_comparison D m X y one (num 2) C hm (.allI (.impI (by
    rw [hx,h1,h2]
    exact le_congr (one_mul _).eqSymm (.eqRefl _) ((Prf.impE h.allOpen.wk Prf.hyp0).andE₁))))
  have bw := divisor_weight_comparison D m y X (num 2) one C hm (.allI (.impI (by
    rw [hx,h1,h2]
    exact le_congr (.eqRefl _) (congrAdd (one_mul _).eqSymm (.eqRefl _))
      ((Prf.impE h.allOpen.wk Prf.hyp0).andE₂))))
  have twice : Γ ⊢[PRAAx] num 2*a ≐ a+a := by ipra_ring
  have low := (congrMul (.eqRefl (num 2)) lo.eqSymm).eqTrans twice
  have high := (one_mul _).eqTrans hi.eqSymm
  exact .andI (le_congr high (congrAdd low (.eqRefl _)) fw) (le_congr low (congrAdd high (.eqRefl _)) bw)

/-- The scaled allowance for a single divisor, after reserving the
two unscaled units for the floor comparison. -/
def progressionFloorAllowance (t : PTm 2) : PTm 2 :=
  let y := cutoffTm t
  let b := succ (blog (num 2*y))
  num 45501*succ (isqrt y)*(b*b)*comparatorWeightPrecision

/-- The remaining comparisons may be given one divisor column at a time
above the elementary cutoffs. The divisor sum and budget are discharged
inside iPRA. -/
theorem grh_of_comparator_progression_gaps
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) (Syn.shift (degreeTm (var 1))) ⟶
        progressionFloorGap (Syn.shift comparatorWeightPrecision) (Syn.shift (cutoffTm (var 0))) (var 0)
          (Syn.shift (progressionFloorAllowance (var 0))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_comparator_floor_gap
  refine .impI ?_
  let Δ := [largeRange ⋏ sieveLargeRange]
  let m := degreeTm (var 1 : PTm 2)
  let y := cutoffTm (var 0 : PTm 2)
  let D := comparatorWeightPrecision
  let B := monus (LiteralRatioBudget.comparatorPrice (var 1) (var 0)) (num 2)*D
  let C := progressionFloorAllowance (var 0)
  have hm : Δ ⊢[PRAAx] le one m := degree_one_le _
  have sums := comparator_floor_gap_of_divisors D m y C hm (.impE h.wk Prf.hyp0)
  let b := succ (blog (num 2*y))
  let R := num 45501*m*succ (isqrt y)*(b*b)
  have r0 : Δ ⊢[PRAAx] monus (LiteralRatioBudget.comparatorPrice (var 1) (var 0)) (num 2) ≐ R :=
    (congrMonus (add_comm R (num 2)) (.eqRefl _)).eqTrans (add_monus' R (num 2))
  have bound : Δ ⊢[PRAAx] C*m ≐ R*D := by
    dsimp only [C,R,D,m,b,y,progressionFloorAllowance]
    ipra_ring
  have cap : Δ ⊢[PRAAx] le (C*m) B :=
    le_congr bound.eqSymm (congrMul r0.eqSymm (.eqRefl _)) (le_refl _)

  exact .andI (le_trans sums.andE₁ (add_le_add_left _ cap))
    (le_trans sums.andE₂ (add_le_add_left _ cap))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorProgressionWeights

import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorProgressionWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicDyadic

/-!
# Harmonic weights on the actual comparator progressions

The harmonic numerator and the dyadic floor logarithm use the same retained
prime-power row and the same residue test. The common mesh at the larger
cutoff makes it possible to sum both enclosures and compare the two cutoffs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorHarmonicProgressions

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open PrimePowerCutoffTable (cutoffTable retainedCount retainedIndices cutoff_retained cutoff_table_row
  shift_cutoffTable shift_retainedCount row baseAt exponentAt powerAt)
open ComparatorProgressionWeights (progressionBody progressionWeight progression_body_at progressionFloorGap
  progressionFloorAllowance grh_of_comparator_progression_gaps)
open ComparatorDyadicWeights (comparatorWeightPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Harmonic weight of a retained row with its exact residue indicator. -/
def harmonicBody : PTm 2 :=
  let z := var 1
  let a := entry (fstT (sndT z)) (var 0)
  let mesh := fstT (fstT z)
  let denom := sndT (fstT z)
  harmonicLogNumerator mesh (fstT a) denom *
    eqb (rem (monus (sndT a) one) (sndT (sndT z))) zero

/-- The exact harmonic numerator sum on a comparator divisor progression. -/
def harmonicWeight (M F y r : PTm n) : PTm n :=
  ap2 (sumF harmonicBody) (retainedCount y) (pairT (pairT M F) (pairT (cutoffTable y) r))

/-- Read the harmonic weight and residue indicator at the supplied row. -/
theorem harmonic_body_at (i M F R r : PTm n) :
    Γ ⊢[PRAAx] inst2 harmonicBody i (pairT (pairT M F) (pairT R r)) ≐
      harmonicLogNumerator M (fstT (entry R i)) F *
        eqb (rem (monus (sndT (entry R i)) one) r) zero := by
  let z := pairT (pairT M F) (pairT R r)
  have HF := fst_pair (Γ := Γ) (pairT M F) (pairT R r)
  have HR := snd_pair (Γ := Γ) (pairT M F) (pairT R r)
  have heM := (congrFst HF).eqTrans (fst_pair M F)
  have heF := (congrSnd HF).eqTrans (snd_pair M F)
  have heR := (congrFst HR).eqTrans (fst_pair R r)
  have her := (congrSnd HR).eqTrans (snd_pair R r)
  have herow : Γ ⊢[PRAAx] entry (fstT (sndT z)) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [heR, .eqRefl i]
  have he :=
    congrMonus (congrAp2 (sumF hB) (congrMul heM (congrFst herow)) heF)
      (congrAp2 (sumF hB) heM heF)
  have hb : Γ ⊢[PRAAx] eqb (rem (monus (sndT (entry (fstT (sndT z)) i)) one) (sndT (sndT z))) zero ≐
      eqb (rem (monus (sndT (entry R i)) one) r) zero := by
    ipra_congr (eqb (rem (monus (var 0) one) (var 1)) zero : PTm 2) with [congrSnd herow, her]
  simp only [harmonicBody, inst2, harmonicLogNumerator, S, rem, subst_ap2, subst_eqb,
    subst_entry, subst_fstT, subst_sndT, PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul he hb

private theorem base_in_range (y i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedCount y)) :
    Γ ⊢[PRAAx] le one (fstT (entry (cutoffTable y) i)) ⋏ le (fstT (entry (cutoffTable y) i)) y := by
  let j := entry (retainedIndices y) i
  have h := cutoff_retained y i hi
  have p : Γ ⊢[PRAAx] le one (baseAt y j) :=
    le_trans le_one_two (Prf.andE₁ h.andE₁)
  have upper := le_trans (le_congr (pw_one (baseAt y j)) (.eqRefl _)
    (pw_le_pw_exp p h.andE₂.andE₁)) h.andE₂.andE₂
  have eq := (congrFst (cutoff_table_row y i hi)).eqTrans (fst_pair (baseAt y j) (powerAt y j))
  exact .andI (le_congr (.eqRefl _) eq.eqSymm p) (le_congr eq.eqSymm (.eqRefl _) upper)

private abbrev mesh (X D : PTm n) : PTm n := harmonicDyadicMesh X D
private abbrev denom (X D : PTm n) : PTm n := fact (harmonicDyadicHorizon X D)

/-- The common scale on both dyadic progression sums is the harmonic
numerator for two. -/
abbrev harmonicUnit (X D : PTm n) : PTm n := harmonicLogNumerator (mesh X D) (num 2) (denom X D)

private theorem shift_mesh (X D : PTm n) :
    Syn.shift (mesh X D) = mesh (Syn.shift X) (Syn.shift D) := by
  simp only [mesh, harmonicDyadicMesh, Syn.shift, pw, blog, subst_ap1, subst_ap2, PTm.subst_num,
    PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_succ]

private theorem shift_denom (X D : PTm n) :
    Syn.shift (denom X D) = denom (Syn.shift X) (Syn.shift D) := by
  simp only [denom, harmonicDyadicMesh, harmonicDyadicHorizon, Syn.shift, fact, pw, blog,
    subst_ap1, subst_ap2, PTm.subst_num, PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

private theorem shift_unit (X D : PTm n) :
    Syn.shift (harmonicUnit X D) = harmonicUnit (Syn.shift X) (Syn.shift D) := by
  unfold harmonicUnit
  have lift (M F : PTm n) : Syn.shift (harmonicLogNumerator M (num 2) F) =
      harmonicLogNumerator (Syn.shift M) (num 2) (Syn.shift F) := by
    simp only [harmonicLogNumerator, S, Syn.shift, PTm.subst_monus, PTm.subst_mul, subst_ap2, PTm.subst_num]
  rw [lift, shift_mesh, shift_denom]

private theorem point_bounds (i D y X r : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedCount y))
    (hy : Γ ⊢[PRAAx] le y X) :
    let U := harmonicUnit X D
    let b := inst2 progressionBody i (pairT D (pairT (cutoffTable y) r))
    let h := inst2 harmonicBody i (pairT (pairT (mesh X D) (denom X D)) (pairT (cutoffTable y) r))
    Γ ⊢[PRAAx] le (U*b) (D*h+U) ⋏ le (D*h) (U*b+num 2*U) := by
  let U := harmonicUnit X D
  let P := entry (cutoffTable y) i
  let z := eqb (rem (monus (sndT P) one) r) zero
  let v := blog (pw (fstT P) D)
  let w := harmonicLogNumerator (mesh X D) (fstT P) (denom X D)
  have p := base_in_range y i hi
  have b := harmonic_dyadic_floor_at_cutoff (D := D) p.andE₁ (le_trans p.andE₂ hy)
  have rB : Γ ⊢[PRAAx] inst2 progressionBody i (pairT D (pairT (cutoffTable y) r)) ≐ v*z :=
    progression_body_at _ _ _ _
  have rH : Γ ⊢[PRAAx] inst2 harmonicBody i
      (pairT (pairT (mesh X D) (denom X D)) (pairT (cutoffTable y) r)) ≐ w*z :=
    harmonic_body_at _ _ _ _ _
  have hz : Γ ⊢[PRAAx] le z one := Common.eqb_le_one _ _
  have err (A : PTm n) : Γ ⊢[PRAAx] le (A*z) A :=
    le_congr (.eqRefl _) (Common.mul_one_right A) (mul_le_mul_left A hz)
  have l : Γ ⊢[PRAAx] le (U*(v*z)) (D*(w*z)+U) := by
    have lo : Γ ⊢[PRAAx] le ((v*U)*z) ((D*w+U)*z) := mul_le_mul_right z b.andE₁
    exact le_trans (le_congr (by ipra_ring) (by ipra_ring) lo) (add_le_add_left _ (err U))
  have h : Γ ⊢[PRAAx] le (D*(w*z)) (U*(v*z)+num 2*U) := by
    have hi' : Γ ⊢[PRAAx] le ((D*w)*z) ((succ (succ v)*U)*z) := mul_le_mul_right z b.andE₂
    exact le_trans (le_congr (by ipra_ring) (by ipra_ring) hi') (add_le_add_left _ (err (num 2*U)))
  exact .andI (le_congr (congrMul (.eqRefl _) rB).eqSymm
      (congrAdd (congrMul (.eqRefl _) rH).eqSymm (.eqRefl _)) l)
    (le_congr (congrMul (.eqRefl _) rH).eqSymm
      (congrAdd (congrMul (.eqRefl _) rB).eqSymm (.eqRefl _)) h)

/-- Compare both progressions with the same cutoff mesh and charge at most
one or two dyadic units for each retained row. -/
theorem harmonic_progression_enclosures (D y X r : PTm n) (hy : Γ ⊢[PRAAx] le y X) :
    let U := harmonicUnit X D
    let b := progressionWeight D y r
    let h := harmonicWeight (mesh X D) (denom X D) y r
    let N := retainedCount y
    Γ ⊢[PRAAx] le (U*b) (D*h+U*N) ⋏ le (D*h) (U*b+num 2*U*N) := by
  let U := harmonicUnit X D
  let N := retainedCount y
  let zb := pairT D (pairT (cutoffTable y) r)
  let zh := pairT (pairT (mesh X D) (denom X D)) (pairT (cutoffTable y) r)
  have atRow : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (Syn.shift U * inst2 progressionBody (var 0) (Syn.shift zb))
        (Syn.shift D * inst2 harmonicBody (var 0) (Syn.shift zh) + Syn.shift U) ⋏
      le (Syn.shift D * inst2 harmonicBody (var 0) (Syn.shift zh))
        (Syn.shift U * inst2 progressionBody (var 0) (Syn.shift zb) + num 2 * Syn.shift U) := by
    simp only [U, zb, zh, N, shift_unit, shift_mesh, shift_denom, shift_pairT, shift_cutoffTable,
      shift_retainedCount]
    exact point_bounds _ _ _ _ _ Prf.hyp0 (Order.shift_le hy).wk
  have lo := sum_scaled_le_weighted_pair progressionBody harmonicBody (var 1) U D U zb zh one N
    (.allI (.impI (by
      have e : inst2 (var 1 : PTm 2) (var 0 : PTm (n+1)) (Syn.shift (one : PTm n)) = one := by
        simp [inst2, Syn.shift]
      rw [e]
      exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) (Common.mul_one_right _).eqSymm) atRow.andE₁)))
  have hi := sum_scaled_le_weighted_pair harmonicBody progressionBody (var 1) D U (num 2*U) zh zb one N
    (.allI (.impI (by
      have e : inst2 (var 1 : PTm 2) (var 0 : PTm (n+1)) (Syn.shift (one : PTm n)) = one := by
        simp [inst2, Syn.shift]
      rw [e]
      simp only [show Syn.shift (num 2*U) = num 2 * Syn.shift U by
        simp only [Syn.shift, PTm.subst_mul, PTm.subst_num]]
      exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) (Common.mul_one_right _).eqSymm) atRow.andE₂)))
  have count : Γ ⊢[PRAAx] ap2 (sumF (var 1 : PTm 2)) N one ≐ N :=
    (sum_const_param N one).eqTrans (Common.mul_one_right N)
  exact .andI (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl _) count)) lo)
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl _) count)) hi)

private theorem harmonic_unit_pos (X D : PTm n) :
    Γ ⊢[PRAAx] harmonicUnit X D ≐ succ (pred (harmonicUnit X D)) := by
  let U := harmonicUnit X D
  let M := mesh X D
  let L := harmonicDyadicHorizon X D
  let b := succ (blog (pw X D))
  have hM : Γ ⊢[PRAAx] le one M :=
    Common.one_le_two_mul _ (le_trans (Common.one_le_succ _) (le_add_left b D))
  have hb : Γ ⊢[PRAAx] le (num 2) (pw (num 2) b) :=
    le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp le_one_two (Common.one_le_succ _))
  have unit : Γ ⊢[PRAAx] le (fact L) (num 2*U) :=
    (harmonic_dyadic_unit_bounds hM (mul_le_mul_left M hb)).andE₁
  have pos := le_trans (Common.one_le_of_pos (Primes.fact_pos L)) unit
  refine .orE (zero_or_succ U) ?_ Prf.hyp0
  have bad := le_congr (.eqRefl _) (mul_eq_zero_of_right (a := num 2) Prf.hyp0) pos.wk
  exact Foundations.BoundedReflection.one_ne_zero _ (le_antisymm bad (zero_le one))

/-- Transfer a signed comparison of harmonic progression sums at any two
cutoffs to the exact dyadic sums, paying the appropriate row-count reserve. -/
theorem progression_floor_le_of_harmonic (X D x y r a b C : PTm n)
    (hx : Γ ⊢[PRAAx] le x X) (hy : Γ ⊢[PRAAx] le y X)
    (h : Γ ⊢[PRAAx] le (a * harmonicWeight (mesh X D) (denom X D) x r)
      (b * harmonicWeight (mesh X D) (denom X D) y r + C*harmonicUnit X D)) :
    Γ ⊢[PRAAx] le (a*progressionWeight D x r)
      (b*progressionWeight D y r + (D*C+a*retainedCount x+num 2*b*retainedCount y)) := by
  let U := harmonicUnit X D
  let S := progressionWeight D x r
  let T := progressionWeight D y r
  let H := harmonicWeight (mesh X D) (denom X D) x r
  let K := harmonicWeight (mesh X D) (denom X D) y r
  let N := retainedCount x
  let P := retainedCount y
  let E := D*C+a*N+num 2*b*P
  have lo := (harmonic_progression_enclosures D x X r hx).andE₁
  have hi := (harmonic_progression_enclosures D y X r hy).andE₂
  have h₁ : Γ ⊢[PRAAx] le (U*(a*S)) (D*(a*H)+U*(a*N)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left a lo)
  have h₂ : Γ ⊢[PRAAx] le (D*(a*H)+U*(a*N)) (b*(D*K)+U*(D*C+a*N)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (U*(a*N)) (mul_le_mul_left D h))
  have h₃ : Γ ⊢[PRAAx] le (b*(D*K)+U*(D*C+a*N)) (U*(b*T+E)) :=
    le_congr (.eqRefl _) (by dsimp only [E]; ipra_ring)
      (add_le_add_right (U*(D*C+a*N)) (mul_le_mul_left b hi))
  exact mul_le_cancel_at (harmonic_unit_pos X D) (le_trans h₁ (le_trans h₂ h₃))

/-- Signed harmonic comparisons at the two report cutoffs. Both numerators
use the common mesh at the larger cutoff. -/
abbrev harmonicProgressionGap (D y r C : PTm n) : Fm PTm n :=
  let X := num 2*y
  let U := harmonicUnit X D
  let A := harmonicWeight (mesh X D) (denom X D) y r
  let B := harmonicWeight (mesh X D) (denom X D) X r
  le B (num 2*A+C*U) ⋏ le (num 2*A) (B+C*U)

/-- A common reserve of four units for each retained row covers both
signed comparisons after transfer. -/
theorem progression_floor_gap_of_harmonic (D y r C : PTm n)
    (h : Γ ⊢[PRAAx] harmonicProgressionGap D y r C) :
    Γ ⊢[PRAAx] progressionFloorGap D y r
      (D*C+num 4*(retainedCount y+retainedCount (num 2*y))) := by
  let X := num 2*y
  let U := harmonicUnit X D
  let A := harmonicWeight (mesh X D) (denom X D) y r
  let B := harmonicWeight (mesh X D) (denom X D) X r
  let N := retainedCount y
  let P := retainedCount X
  have range : Γ ⊢[PRAAx] le y X :=
    le_congr (one_mul y) (.eqRefl _) (mul_le_mul_right y le_one_two)
  have f : Γ ⊢[PRAAx] le (one*B) (num 2*A+C*U) :=
    le_congr (one_mul B).eqSymm (.eqRefl _) h.andE₁
  have b : Γ ⊢[PRAAx] le (num 2*A) (one*B+C*U) :=
    le_congr (.eqRefl _) (congrAdd (one_mul B).eqSymm (.eqRefl _)) h.andE₂
  have f' := progression_floor_le_of_harmonic X D X y r (one : PTm n) (num 2) C
    (le_refl X) range f
  have b' := progression_floor_le_of_harmonic X D y X r (num 2) one C range (le_refl X) b
  have p4 : Γ ⊢[PRAAx] le P (num 4*P) :=
    le_congr (one_mul P) (.eqRefl _) (mul_le_mul_right P (Common.one_le_succ (num 3)))
  have n4 : Γ ⊢[PRAAx] le (num 2*N) (num 4*N) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_add_right (num 2*N) (num 2*N))
  have p4' : Γ ⊢[PRAAx] le (num 2*P) (num 4*P) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_add_right (num 2*P) (num 2*P))
  have fcap : Γ ⊢[PRAAx] le (D*C+one*P+num 2*num 2*N) (D*C+num 4*(N+P)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_left (D*C) (add_le_add_left (num 4*N) p4))
  have bcap : Γ ⊢[PRAAx] le (D*C+num 2*N+num 2*one*P) (D*C+num 4*(N+P)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (D*C) (add_le_add₂ n4 p4'))
  exact .andI
    (le_congr (one_mul _) (.eqRefl _) (le_trans f' (add_le_add_left _ fcap)))
    (le_congr (.eqRefl _) (congrAdd (one_mul _) (.eqRefl _)) (le_trans b' (add_le_add_left _ bcap)))

private abbrev reportProgressionScale (t : PTm 2) : PTm 2 :=
  let y := cutoffTm t
  let b := succ (blog (num 2*y))
  succ (isqrt y)*(b*b)

/-- The unscaled harmonic allowance leaves room for conversion to the literal
dyadic tables at the existing row-count-dependent precision. -/
abbrev comparatorHarmonicAllowance (t : PTm 2) : PTm 2 := num 45500*reportProgressionScale t

private theorem harmonic_allowance_le {Δ : List (Fm PTm 2)} :
    let D := comparatorWeightPrecision
    let y := cutoffTm (var 0)
    Δ ⊢[PRAAx] le (D*comparatorHarmonicAllowance (var 0) +
        num 4*(retainedCount y+retainedCount (num 2*y)))
      (progressionFloorAllowance (var 0)) := by
  let y := cutoffTm (var 0 : PTm 2)
  let m := degreeTm (var 1 : PTm 2)
  let b := succ (blog (num 2*y))
  let S := reportProgressionScale (var 0)
  let N := retainedCount y+retainedCount (num 2*y)
  let D := comparatorWeightPrecision
  let C := comparatorHarmonicAllowance (var 0)
  have hm : Δ ⊢[PRAAx] le one m := degree_one_le _
  have hmN : Δ ⊢[PRAAx] le (num 2*N) (num 2*m*N) :=
    le_congr (one_mul _) (by ipra_ring) (mul_le_mul_right (num 2*N) hm)
  have hN : Δ ⊢[PRAAx] le (num 4*N) (num 2*D) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (mul_le_mul_left (num 2) (le_trans hmN (le_succ_self (num 2*m*N))))
  have hy : Δ ⊢[PRAAx] le one y :=
    le_trans (Common.one_le_succ (num 99)) (le_add_left (num 100) (var 0))
  have hs : Δ ⊢[PRAAx] le one (isqrt y) :=
    Isqrt.le_of_sq_le (le_congr (one_mul one).eqSymm (.eqRefl _) hy)
  have hS : Δ ⊢[PRAAx] le (num 2) S :=
    le_congr (Common.mul_one_right (num 2)) (.eqRefl _)
      (le_trans (mul_le_mul_right one (Order.succ_le_succ hs))
        (mul_le_mul_left _ (Common.one_le_mul b b (Common.one_le_succ _) (Common.one_le_succ _))))
  have hDS := add_le_add_left (D*C) (mul_le_mul_right D hS)
  have endEq : Δ ⊢[PRAAx] D*C+S*D ≐ progressionFloorAllowance (var 0) := by
    dsimp only [C, S, comparatorHarmonicAllowance, reportProgressionScale, progressionFloorAllowance]
    ipra_ring
  exact le_trans (add_le_add_left _ hN)
    (le_congr (congrAdd (.eqRefl _) (.eqRefl _)) endEq hDS)

/-- Transfer a harmonic column at the literal report allowance to the
corresponding dyadic column with its full row-count reserve. -/
theorem report_floor_gap_of_harmonic {Δ : List (Fm PTm 3)}
    (h : Δ ⊢[PRAAx] harmonicProgressionGap (Syn.shift comparatorWeightPrecision)
      (Syn.shift (cutoffTm (var 0))) (var 0) (Syn.shift (comparatorHarmonicAllowance (var 0)))) :
    Δ ⊢[PRAAx] progressionFloorGap (Syn.shift comparatorWeightPrecision)
      (Syn.shift (cutoffTm (var 0))) (var 0) (Syn.shift (progressionFloorAllowance (var 0))) := by
  let D := Syn.shift comparatorWeightPrecision
  let y := Syn.shift (cutoffTm (var 0 : PTm 2))
  let C := Syn.shift (comparatorHarmonicAllowance (var 0))
  have e := progression_floor_gap_of_harmonic D y (var 0) C h
  have allowance := Order.shift_le (harmonic_allowance_le (Δ := []))
  have cap : Δ ⊢[PRAAx] le (D*C+num 4*(retainedCount y+retainedCount (num 2*y)))
      (Syn.shift (progressionFloorAllowance (var 0))) := by
    have a := allowance.weaken (show ([] : List (Fm PTm 3)) ⊆ Δ from by simp)
    simpa only [D,y,C,show ∀ a b : PTm 2, Syn.shift (a+b) = Syn.shift a+Syn.shift b from
      fun _ _ => PTm.subst_add _ _ _, show ∀ a b : PTm 2, Syn.shift (a*b) = Syn.shift a*Syn.shift b from
      fun _ _ => PTm.subst_mul _ _ _, show ∀ k : ℕ, Syn.shift (num k : PTm 2) = num k from
      fun _ => PTm.subst_num _ _, shift_retainedCount] using a
  exact .andI (le_trans e.andE₁ (add_le_add_left _ cap)) (le_trans e.andE₂ (add_le_add_left _ cap))

/-- Uniform signed harmonic estimates on each actual divisor progression
suffice for the original closed GRH formula. The precision and price come
from the literal comparator, including the reserve for the row errors. -/
theorem grh_of_comparator_harmonic_progressions
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) (Syn.shift (degreeTm (var 1))) ⟶
        harmonicProgressionGap (Syn.shift comparatorWeightPrecision) (Syn.shift (cutoffTm (var 0)))
          (var 0) (Syn.shift (comparatorHarmonicAllowance (var 0))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_comparator_progression_gaps
  refine .impI ?_
  have comps := Prf.impE h.wk Prf.hyp0
  exact .allI (.impI (report_floor_gap_of_harmonic (Prf.impE comps.allOpen.wk Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorHarmonicProgressions

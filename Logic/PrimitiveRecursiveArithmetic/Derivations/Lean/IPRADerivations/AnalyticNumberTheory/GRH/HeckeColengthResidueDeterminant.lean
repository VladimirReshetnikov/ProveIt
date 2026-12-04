import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueSums
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueZeroFold
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitFold
import IPRADerivations.AnalyticNumberTheory.GRH.RuntimeDeterminantSignReading

/-!
# Determinant in the coded Hecke residue algebra

The retained permutation words select the actual matrix entries. Their
products use the same residue tensor and their signs are read in the
same finite scalar ring.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count subst_count digit subst_digit parity subst_parity parity_cases)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RuntimeDeterminantPermutationReading (eval_entry retainedEquiv retainedPermutation_digit)
open RuntimeDeterminantSignReading (sign_eq_parity_power)
open StandardArithmetic (eval_eq_single eval_zero eval_monus)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthResidueAlgebra
  (productFold subst_productFold productVector product_fold_reads_prod readResidueVector read_residue_vector_of_value_eq)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_congr zero_coordinates_at)
open HeckeColengthResidueZeroFold (product_fold_zero_at)
open HeckeColengthResidueUnitFold (product_fold_single_factor)
open HeckeColengthResidueSums
  (weightedVector subst_weightedVector weighted_vector_at weighted_vector_reads_sum weightedCoordinate
    weighted_coordinate_single)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 370000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def factorData (A m w : PTm k) : PTm k := pairT A (pairT m w)

ipra_subst factorData [subst_pairT]

private def factorTerm (A m w i : PTm k) : PTm k := cell A (digit m w i) i

ipra_subst factorTerm [subst_cell, subst_digit]

private def factorBody : PTm 2 :=
  factorTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem factor_body_at (A m w i : PTm k) :
    Γ ⊢[PRAAx] inst2 factorBody i (factorData A m w) ≐ factorTerm A m w i := by
  simp only [factorBody, factorData, inst2, subst_factorTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) A (pairT m w)
  ipra_congr (factorTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair A (pairT m w), (congrFst tail).eqTrans (fst_pair m w),
      (congrSnd tail).eqTrans (snd_pair m w), .eqRefl i]

private def termsData (q T D U A m : PTm k) : PTm k :=
  pairT (pairT q T) (pairT (pairT D U) (pairT A m))

ipra_subst termsData [subst_pairT]

/-- The actual product of the matrix entries selected by a retained permutation. -/
def productTerm (q T D U A m s : PTm k) : PTm k :=
  productFold factorBody q T D U m (factorData A m (wordCode m s))

ipra_subst productTerm [subst_productFold, subst_wordCode, subst_factorData]

/-- A zero entry selected by the determinant word kills the product
term at every residue coordinate. -/
theorem product_term_zero_at (q T D U A m s i : PTm k) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] zeroCoordinates (cell A (digit m (wordCode m s) i) i) D) :
    Γ ⊢[PRAAx] zeroCoordinates (productTerm q T D U A m s) D :=
  product_fold_zero_at factorBody q T D U m i (factorData A m (wordCode m s)) hi
    (zero_coordinates_congr D (factor_body_at A m (wordCode m s) i).eqSymm h)

/-- A retained product with one distinguished factor reduces to that
factor under the actual residue multiplication step equations. -/
theorem product_term_single_factor (q T D U V A m s p : PTm k) (hp : Γ ⊢[PRAAx] lt p m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift A) (digit (Syn.shift m) (wordCode (Syn.shift m) (Syn.shift s)) (var 0)) (var 0) ≐
        sel (eqb (var 0) (Syn.shift p)) (Syn.shift V) (Syn.shift U)))
    (hUU : Γ ⊢[PRAAx] productVector q T D U U ≐ U)
    (hUV : Γ ⊢[PRAAx] productVector q T D U V ≐ V)
    (hVU : Γ ⊢[PRAAx] productVector q T D V U ≐ V) :
    Γ ⊢[PRAAx] productTerm q T D U A m s ≐ V := by
  refine product_fold_single_factor factorBody q T D U V m p (factorData A m (wordCode m s)) hp ?_ hUU hUV hVU
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have eq := (factor_body_at (Γ := Δ) (Syn.shift A) (Syn.shift m)
    (wordCode (Syn.shift m) (Syn.shift s)) (var 0)).eqTrans (h.allOpen.wk.impE Prf.hyp0)
  simpa only [Δ, Syn.shift, subst_factorData, subst_wordCode] using eq

private def productBody : PTm 2 :=
  productTerm (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1))))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

private def signResidue (q m w : PTm k) : PTm k :=
  sel (parity m w) (monus q one) one

ipra_subst signResidue [sel, subst_parity]

private def signTerm (q m s : PTm k) : PTm k := signResidue q m (wordCode m s)

ipra_subst signTerm [subst_signResidue, subst_wordCode]

private def signBody : PTm 2 :=
  signTerm (fstT (fstT (var 1))) (sndT (sndT (sndT (var 1)))) (var 0)

private theorem product_body_at (q T D U A m s : PTm k) :
    Γ ⊢[PRAAx] inst2 productBody s (termsData q T D U A m) ≐ productTerm q T D U A m s := by
  simp only [productBody, termsData, inst2, subst_productTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have qt := fst_pair (Γ := Γ) (pairT q T) (pairT (pairT D U) (pairT A m))
  have tail := snd_pair (Γ := Γ) (pairT q T) (pairT (pairT D U) (pairT A m))
  have du := (congrFst tail).eqTrans (fst_pair (pairT D U) (pairT A m))
  have am := (congrSnd tail).eqTrans (snd_pair (pairT D U) (pairT A m))
  ipra_congr (productTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [(congrFst qt).eqTrans (fst_pair q T), (congrSnd qt).eqTrans (snd_pair q T),
      (congrFst du).eqTrans (fst_pair D U), (congrSnd du).eqTrans (snd_pair D U),
      (congrFst am).eqTrans (fst_pair A m), (congrSnd am).eqTrans (snd_pair A m), .eqRefl s]

private theorem sign_body_at (q T D U A m s : PTm k) :
    Γ ⊢[PRAAx] inst2 signBody s (termsData q T D U A m) ≐ signTerm q m s := by
  simp only [signBody, termsData, inst2, subst_signTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have qt := fst_pair (Γ := Γ) (pairT q T) (pairT (pairT D U) (pairT A m))
  have tail := snd_pair (Γ := Γ) (pairT q T) (pairT (pairT D U) (pairT A m))
  have am := (congrSnd tail).eqTrans (snd_pair (pairT D U) (pairT A m))
  ipra_congr (signTerm (var 0) (var 1) (var 2) : PTm 3)
    with [(congrFst qt).eqTrans (fst_pair q T), (congrSnd am).eqTrans (snd_pair A m), .eqRefl s]

private theorem read_sign_residue (q m w : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e)
    (σ : Equiv.Perm (Fin (termValue m e)))
    (hd : ∀ i : Fin (termValue m e), termValue (digit m w (num i.val)) e = (σ i).val) :
    (termValue (signResidue q m w) e : ZMod (termValue q e)) =
      ((Equiv.Perm.sign σ : ℤ) : ZMod (termValue q e)) := by
  rw [sign_eq_parity_power m w e σ hd, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have cases := naturalTerms_sound (parity_cases (Γ := []) m w) e (by simp)
  change termValue (parity m w) e = termValue zero e ∨
    termValue (parity m w) e = termValue one e at cases
  have read_one : termValue (one : PTm k) e = 1 := eval_numeral 1 e
  rcases cases with h₀ | h₁
  · have h := eval_eq_single (A := parity m w ≐ zero) e h₀
      (sel_zero (a := monus q one) (d := one) Prf.hyp0)
    rw [signResidue, h, h₀, eval_zero, read_one]
    simp
  · have h := eval_eq_single (A := parity m w ≐ one) e h₁
      (sel_one (a := monus q one) (d := one) Prf.hyp0)
    rw [signResidue, h, h₁, eval_monus, read_one, Nat.cast_sub (by omega), ZMod.natCast_self]
    simp

/-- The determinant coordinates of the given coded residue matrix. -/
def residueDeterminant (q T D U A m : PTm k) : PTm k :=
  weightedVector signBody productBody q D (count m) (termsData q T D U A m)

ipra_subst residueDeterminant [subst_weightedVector, subst_count, subst_termsData]

/-- The object calculation returns the actual weighted sum at every
live determinant coordinate. -/
theorem residue_determinant_at (q T D U A m l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐
      weightedCoordinate signBody productBody q (count m) (termsData q T D U A m) l :=
  weighted_vector_at _ _ _ _ _ _ _ hl

/-- When the other retained words vanish and the remaining word is
even, the actual determinant coordinate is its folded product residue. -/
theorem residue_determinant_single_at (q T D U A m r l : PTm k)
    (hr : Γ ⊢[PRAAx] lt r (count m)) (hl : Γ ⊢[PRAAx] lt l D)
    (heven : Γ ⊢[PRAAx] parity m (wordCode m r) ≐ zero)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (count m)) ⟶ neg (var 0 ≐ Syn.shift r) ⟶
      zeroCoordinates (productTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U)
        (Syn.shift A) (Syn.shift m) (var 0)) (Syn.shift D))) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐
      rem (entry (productTerm q T D U A m r) l) q := by
  let X := termsData q T D U A m
  have hZero : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (count m)) ⟶ neg (var 0 ≐ Syn.shift r) ⟶
      entry (inst2 productBody (var 0) (Syn.shift X)) (Syn.shift l) ≐ zero) := by
    refine .allI (.impI (.impI ?_))
    let Δ := neg (var 0 ≐ Syn.shift r) :: lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
    have hz := ((h.allOpen.wk.wk).impE (Prf.hyp0.wk : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (count m)))).impE Prf.hyp0
    have hl' : Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift l) (Syn.shift D) := by
      simpa only [Fm.shift, subst_lt, Syn.shift] using hl.shift
    have eq := (entry_congr (product_body_at (Γ := Δ) (Syn.shift q) (Syn.shift T) (Syn.shift D)
      (Syn.shift U) (Syn.shift A) (Syn.shift m) (var 0)) (.eqRefl (Syn.shift l))).eqTrans
        (zero_coordinates_at _ _ _ hz hl'.wk.wk)
    simpa only [Δ, X, Syn.shift, subst_termsData] using eq
  have hTerm := congrMul ((sign_body_at q T D U A m r).eqTrans (sel_zero heven))
    (entry_congr (product_body_at q T D U A m r) (.eqRefl l))
  exact (residue_determinant_at q T D U A m l hl).eqTrans
    ((weighted_coordinate_single signBody productBody q (count m) X l r hr hZero).eqTrans
      (congrAp2 remF (hTerm.eqTrans (one_mul _)) (.eqRefl q)))

/-- Read the matrix using the same residue scalar map and basis. -/
noncomputable def residueMatrix {K : Type*} [CommRing K] {q : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue q e) →+* K) (A m D : PTm k) (basis : Fin (termValue D e) → K) :
    Matrix (Fin (termValue m e)) (Fin (termValue m e)) K :=
  fun j i => readResidueVector φ (cell A (num j.val) (num i.val)) D basis

/-- The literal determinant term reads as the determinant of the same
matrix in the residue algebra with the supplied table and unit. -/
theorem residue_determinant_reads_det {K : Type*} [CommRing K] {q : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue q e) →+* K) (T D U A m : PTm k)
    (hq : 0 < termValue q e) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      φ (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hU : readResidueVector φ U D basis = 1) :
    readResidueVector φ (residueDeterminant q T D U A m) D basis =
      (residueMatrix φ A m D basis).det := by
  classical
  unfold residueDeterminant
  rw [weighted_vector_reads_sum φ _ _ _ _ _ hq, Matrix.det_apply]
  let E := retainedEquiv m e
  let X := termsData q T D U A m
  calc
    _ = ∑ s : Fin (termValue (count m) e),
        φ (termValue (inst2 signBody (num s.val) X) e) *
          readResidueVector φ (inst2 productBody (num s.val) X) D basis :=
      (Fin.sum_univ_eq_sum_range (fun s : ℕ =>
        φ (termValue (inst2 signBody (num s) X) e) *
          readResidueVector φ (inst2 productBody (num s) X) D basis) _).symm
    _ = ∑ s : Fin (termValue (count m) e), ((Equiv.Perm.sign (E s) : ℤ) : K) *
        ∏ i : Fin (termValue m e), residueMatrix φ A m D basis (E s i) i := by
      apply Finset.sum_congr rfl
      intro s _
      let w := wordCode m (num s.val)
      have digits (i : Fin (termValue m e)) : termValue (digit m w (num i.val)) e = (E s i).val :=
        (retainedPermutation_digit m e s i).symm
      have sign := read_sign_residue q m w e hq (E s) digits
      rw [StandardArithmetic.eval_eq e (sign_body_at q T D U A m (num s.val)), signTerm, sign, map_intCast,
        read_residue_vector_of_value_eq φ D basis
          (StandardArithmetic.eval_eq e (product_body_at q T D U A m (num s.val))),
        productTerm, product_fold_reads_prod φ _ _ _ _ _ _ hq basis h hU]
      congr 1
      refine (Fin.prod_univ_eq_prod_range (fun i : ℕ =>
        readResidueVector φ (inst2 factorBody (num i) (factorData A m w)) D basis) _).symm.trans ?_
      apply Finset.prod_congr rfl
      intro i _
      rw [read_residue_vector_of_value_eq φ D basis
        (StandardArithmetic.eval_eq e (factor_body_at A m w (num i.val)))]
      apply read_residue_vector_of_value_eq φ D basis
      simp only [factorTerm, cell, eval_entry, eval_numeral, digits i]
    _ = _ := by
      simp only [Units.smul_def, zsmul_eq_mul]
      exact E.sum_comp (fun σ : Equiv.Perm (Fin (termValue m e)) =>
        ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, residueMatrix φ A m D basis (σ i) i)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminant

import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueFoldLinearity
import IPRADerivations.Foundations.RuntimePermutationInverse
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSums
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueZeroFold
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitFold
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.RuntimeDeterminantSignReading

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
  (count subst_count digit subst_digit parity subst_parity parity_cases checker_reflection digit_bound
    retained_bound retained_valid)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (preimage subst_preimage preimage_spec digit_injective)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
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
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueFoldLinearity (product_fold_one_factor_add)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)
open HeckeColengthResidueSums
  (weightedVector subst_weightedVector weighted_vector_at weighted_vector_reads_sum weightedCoordinate
    weighted_coordinate_single weighted_coordinate_add weighted_coordinate_as_residue_sum weighted_coordinate_scale)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 370000

variable {k : ℕ} {Γ : List (Fm PTm k)}

def factorData (A m w : PTm k) : PTm k := pairT A (pairT m w)

ipra_subst factorData [subst_pairT]

private def factorTerm (A m w i : PTm k) : PTm k := cell A (digit m w i) i

ipra_subst factorTerm [subst_cell, subst_digit]

def factorBody : PTm 2 :=
  factorTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem factor_body_at (A m w i : PTm k) :
    Γ ⊢[PRAAx] inst2 factorBody i (factorData A m w) ≐ factorTerm A m w i := by
  simp only [factorBody, factorData, inst2, subst_factorTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) A (pairT m w)
  ipra_congr (factorTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair A (pairT m w), (congrFst tail).eqTrans (fst_pair m w),
      (congrSnd tail).eqTrans (snd_pair m w), .eqRefl i]

def termsData (q T D U A m : PTm k) : PTm k :=
  pairT (pairT q T) (pairT (pairT D U) (pairT A m))

ipra_subst termsData [subst_pairT]

/-- The actual product of the matrix entries selected by a retained permutation. -/
def productTerm (q T D U A m s : PTm k) : PTm k :=
  productFold factorBody q T D U m (factorData A m (wordCode m s))

ipra_subst productTerm [subst_productFold, subst_wordCode, subst_factorData]

/-- The exact retained terms agree when their selected cells agree at
every live factor position. The retained ranks may be different. -/
theorem product_term_congr_cells (q T D U A B m s t : PTm k)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift A) (digit (Syn.shift m) (wordCode (Syn.shift m) (Syn.shift s)) (var 0)) (var 0) ≐
        cell (Syn.shift B) (digit (Syn.shift m) (wordCode (Syn.shift m) (Syn.shift t)) (var 0)) (var 0))) :
    Γ ⊢[PRAAx] productTerm q T D U A m s ≐ productTerm q T D U B m t := by
  let x := factorData A m (wordCode m s)
  let y := factorData B m (wordCode m t)
  refine product_fold_congr_bounded factorBody factorBody q T D U m x y (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  have left := factor_body_at (Γ := Δ) (Syn.shift A) (Syn.shift m)
    (wordCode (Syn.shift m) (Syn.shift s)) (var 0)
  have right := factor_body_at (Γ := Δ) (Syn.shift B) (Syn.shift m)
    (wordCode (Syn.shift m) (Syn.shift t)) (var 0)
  have eq := left.eqTrans ((h.allOpen.wk.impE live).eqTrans right.eqSymm)
  simpa only [Δ, x, y, Syn.shift, subst_factorData, subst_wordCode] using eq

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

/-- At the replaced factor the first vector is the residue sum of the
other two. At every other factor all three vectors agree. -/
def factorAddition (q D p i S A B : PTm k) : Fm PTm k :=
  ((i ≐ p) ⟶ S ≐ sumVector q D A B) ⋏ (neg (i ≐ p) ⟶ (S ≐ A) ⋏ (S ≐ B))

ipra_subst factorAddition [subst_sumVector]

private theorem factor_addition_readback (q D p i : PTm k) {S A B S' A' B' : PTm k}
    (hs : Γ ⊢[PRAAx] S' ≐ S) (ha : Γ ⊢[PRAAx] A' ≐ A) (hb : Γ ⊢[PRAAx] B' ≐ B)
    (h : Γ ⊢[PRAAx] factorAddition q D p i S A B) :
    Γ ⊢[PRAAx] factorAddition q D p i S' A' B' := by
  have sum : Γ ⊢[PRAAx] sumVector q D A B ≐ sumVector q D A' B' := by
    ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q, .eqRefl D, ha.eqSymm, hb.eqSymm]
  refine .andI (.impI ?_) (.impI ?_)
  · exact hs.wk.eqTrans ((h.andE₁.wk.impE Prf.hyp0).eqTrans sum.wk)
  · let eq := h.andE₂.wk.impE Prf.hyp0
    exact .andI (hs.wk.eqTrans (eq.andE₁.eqTrans ha.wk.eqSymm))
      (hs.wk.eqTrans (eq.andE₂.eqTrans hb.wk.eqSymm))

/-- One-factor addition on the matrix entries of a retained word
splits its actual residue determinant product term. -/
theorem product_term_one_factor_add (q T D U S A B m s p : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] lt p m)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      factorAddition (Syn.shift q) (Syn.shift D) (Syn.shift p) (var 0)
        (cell (Syn.shift S) (digit (Syn.shift m) (wordCode (Syn.shift m) (Syn.shift s)) (var 0)) (var 0))
        (cell (Syn.shift A) (digit (Syn.shift m) (wordCode (Syn.shift m) (Syn.shift s)) (var 0)) (var 0))
        (cell (Syn.shift B) (digit (Syn.shift m) (wordCode (Syn.shift m) (Syn.shift s)) (var 0)) (var 0)))) :
    Γ ⊢[PRAAx] productTerm q T D U S m s ≐
      sumVector q D (productTerm q T D U A m s) (productTerm q T D U B m s) := by
  let w := wordCode m s
  refine product_fold_one_factor_add factorBody factorBody factorBody q T D U m p
    (factorData S m w) (factorData A m w) (factorData B m w) hq hp (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let w' := wordCode (Syn.shift m) (Syn.shift s)
  have atWord := factor_addition_readback (Syn.shift q) (Syn.shift D) (Syn.shift p) (var 0)
    (factor_body_at (Γ := Δ) (Syn.shift S) (Syn.shift m) w' (var 0))
    (factor_body_at (Syn.shift A) (Syn.shift m) w' (var 0))
    (factor_body_at (Syn.shift B) (Syn.shift m) w' (var 0)) (h.allOpen.wk.impE Prf.hyp0)
  simpa only [Δ, w, w', factorAddition, Syn.shift, subst_factorData, subst_wordCode] using atWord

def productBody : PTm 2 :=
  productTerm (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1))))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

private def signResidue (q m w : PTm k) : PTm k :=
  sel (parity m w) (monus q one) one

ipra_subst signResidue [sel, subst_parity]

def signTerm (q m s : PTm k) : PTm k := signResidue q m (wordCode m s)

ipra_subst signTerm [subst_signResidue, subst_wordCode]

def signBody : PTm 2 :=
  signTerm (fstT (fstT (var 1))) (sndT (sndT (sndT (var 1)))) (var 0)

theorem product_body_at (q T D U A m s : PTm k) :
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

theorem sign_body_at (q T D U A m s : PTm k) :
    Γ ⊢[PRAAx] inst2 signBody s (termsData q T D U A m) ≐ signTerm q m s := by
  simp only [signBody, termsData, inst2, subst_signTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have qt := fst_pair (Γ := Γ) (pairT q T) (pairT (pairT D U) (pairT A m))
  have tail := snd_pair (Γ := Γ) (pairT q T) (pairT (pairT D U) (pairT A m))
  have am := (congrSnd tail).eqTrans (snd_pair (pairT D U) (pairT A m))
  ipra_congr (signTerm (var 0) (var 1) (var 2) : PTm 3)
    with [(congrFst qt).eqTrans (fst_pair q T), (congrSnd am).eqTrans (snd_pair A m), .eqRefl s]

/-- One literal signed contribution before the final residue
reduction of the determinant coordinate. -/
def signedResidueTerm (q T D U A m s l : PTm k) : PTm k :=
  signTerm q m s * entry (productTerm q T D U A m s) l

ipra_subst signedResidueTerm [subst_signTerm, subst_productTerm, subst_entry]

private theorem complementary_sign_sum (q m s t : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] parity m (wordCode m t) ≐ monus one (parity m (wordCode m s))) :
    Γ ⊢[PRAAx] signTerm q m t + signTerm q m s ≐ q := by
  have sum : Γ ⊢[PRAAx] one + monus q one ≐ q := (eq_add_of_le hq).eqSymm
  refine .orE (parity_cases m (wordCode m s)) ?_ ?_
  · have ht := h.wk.eqTrans ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one))
    exact (congrAdd (sel_one ht) (sel_zero Prf.hyp0)).eqTrans
      ((add_comm (monus q one) one).eqTrans sum.wk)
  · have ht := h.wk.eqTrans ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_self one))
    exact (congrAdd (sel_zero ht) (sel_one Prf.hyp0)).eqTrans sum.wk

/-- Equal folded products of opposite retained parity cancel modulo
the actual residue precision. -/
theorem signed_residue_cross_pair_zero (q T D U A B m s t l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (hParity : Γ ⊢[PRAAx] parity m (wordCode m t) ≐ monus one (parity m (wordCode m s)))
    (hProduct : Γ ⊢[PRAAx] productTerm q T D U A m t ≐ productTerm q T D U B m s) :
    Γ ⊢[PRAAx] rem (signedResidueTerm q T D U A m t l + signedResidueTerm q T D U B m s l) q ≐ zero := by
  let e := entry (productTerm q T D U B m s) l
  have div := (Division.div_mod_add_mul (x := zero) (k := e) (Common.pos_of_one_le hq)).andE₂
  have terms : Γ ⊢[PRAAx] signedResidueTerm q T D U A m t l + signedResidueTerm q T D U B m s l ≐
      zero + q*e :=
    (congrAdd (congrMul (.eqRefl _) (entry_congr hProduct (.eqRefl l))) (.eqRefl _)).eqTrans
      ((add_mul _ _ _).eqSymm.eqTrans
        ((congrMul (complementary_sign_sum q m s t hq hParity) (.eqRefl e)).eqTrans (zero_add _).eqSymm))
  exact (congrAp2 remF terms (.eqRefl q)).eqTrans (div.eqTrans (rem_zero q))

/-- Equal folded products of opposite retained parity cancel modulo
the actual residue precision. -/
theorem signed_residue_pair_zero (q T D U A m s t l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (hParity : Γ ⊢[PRAAx] parity m (wordCode m t) ≐ monus one (parity m (wordCode m s)))
    (hProduct : Γ ⊢[PRAAx] productTerm q T D U A m t ≐ productTerm q T D U A m s) :
    Γ ⊢[PRAAx] rem (signedResidueTerm q T D U A m t l + signedResidueTerm q T D U A m s l) q ≐ zero :=
  signed_residue_cross_pair_zero q T D U A A m s t l hq hParity hProduct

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

/-- Every literal determinant coordinate is already a reduced
residue at the same modulus. -/
theorem residue_determinant_coordinate_reduced (q T D U A m l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] rem (entry (residueDeterminant q T D U A m) l) q ≐
      entry (residueDeterminant q T D U A m) l := by
  have eq := residue_determinant_at q T D U A m l hl
  unfold weightedCoordinate at eq
  exact (rem_eq_of_eq_rem (Common.pos_of_one_le hq) eq).eqTrans eq.eqSymm

/-- Read the actual signed determinant sum through a compiled body
whose live values are these original signed residue terms. -/
theorem residue_determinant_as_signed_sum_at (f : PTm 2) (q T D U A m l x : PTm k)
    (hl : Γ ⊢[PRAAx] lt l D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ signedResidueTerm (Syn.shift q) (Syn.shift T) (Syn.shift D)
        (Syn.shift U) (Syn.shift A) (Syn.shift m) (var 0) (Syn.shift l))) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ rem (ap2 (sumF f) (count m) x) q := by
  let y := termsData q T D U A m
  refine (residue_determinant_at q T D U A m l hl).eqTrans
    (weighted_coordinate_as_residue_sum signBody productBody f q (count m) y x l (.allI (.impI ?_)))
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let A' := Syn.shift A
  let m' := Syn.shift m
  let l' := Syn.shift l
  let s : PTm (k+1) := var 0
  have live : Δ ⊢[PRAAx] lt s (Syn.shift (count m)) := Prf.hyp0
  have value := congrMul (sign_body_at (Γ := Δ) q' T' D' U' A' m' s)
    (entry_congr (product_body_at q' T' D' U' A' m' s) (.eqRefl l'))
  have actual := (h.allOpen.wk.impE live).eqTrans value.eqSymm
  simpa only [Δ, y, q', T', D', U', A', m', l', s, Syn.shift, subst_termsData] using actual

/-- A shared scalar on all retained product coordinates pulls out of
the literal signed residue determinant coordinate. -/
theorem residue_determinant_scale_terms_at (q T D U S A m l a : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count m)) ⟶
      entry (productTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U)
        (Syn.shift S) (Syn.shift m) (var 0)) (Syn.shift l) ≐
      rem (Syn.shift a * entry (productTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U)
        (Syn.shift A) (Syn.shift m) (var 0)) (Syn.shift l)) (Syn.shift q))) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U S m) l ≐
      rem (a * entry (residueDeterminant q T D U A m) l) q := by
  let X := termsData q T D U S m
  let Y := termsData q T D U A m
  refine (residue_determinant_at q T D U S m l hl).eqTrans
    ((weighted_coordinate_scale signBody productBody q (count m) a X Y l hq ?_).eqTrans
      (congrAp2 remF (congrMul (.eqRefl a) (residue_determinant_at q T D U A m l hl).eqSymm) (.eqRefl q)))
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let S' := Syn.shift S
  let A' := Syn.shift A
  let m' := Syn.shift m
  let l' := Syn.shift l
  let s : PTm (k+1) := var 0
  have se := sign_body_at (Γ := Δ) q' T' D' U' S' m' s
  have sa := sign_body_at (Γ := Δ) q' T' D' U' A' m' s
  have pe := entry_congr (product_body_at (Γ := Δ) q' T' D' U' S' m' s) (.eqRefl l')
  have pa := entry_congr (product_body_at (Γ := Δ) q' T' D' U' A' m' s) (.eqRefl l')
  have scalar := h.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt s (Syn.shift (count m)))
  have terms := pe.eqTrans (scalar.eqTrans (congrAp2 remF (congrMul (.eqRefl (Syn.shift a)) pa.eqSymm) (.eqRefl q')))
  simpa only [Δ, X, Y, q', T', D', U', S', A', m', l', s, Syn.shift, subst_termsData] using
    Prf.andI (se.eqTrans sa.eqSymm) terms

/-- If every retained determinant term splits, the original signed
weighted sum splits at the same residue coordinate. -/
theorem residue_determinant_add_terms_at (q T D U S A B m l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count m)) ⟶
      productTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U)
        (Syn.shift S) (Syn.shift m) (var 0) ≐ sumVector (Syn.shift q) (Syn.shift D)
          (productTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U)
            (Syn.shift A) (Syn.shift m) (var 0))
          (productTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U)
            (Syn.shift B) (Syn.shift m) (var 0)))) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U S m) l ≐
      rem (entry (residueDeterminant q T D U A m) l + entry (residueDeterminant q T D U B m) l) q := by
  let X := termsData q T D U S m
  let Y := termsData q T D U A m
  let Z := termsData q T D U B m
  refine (residue_determinant_at q T D U S m l hl).eqTrans
    ((weighted_coordinate_add signBody productBody q D (count m) X Y Z l hq hl ?_).eqTrans
      (congrAp2 remF (congrAdd (residue_determinant_at q T D U A m l hl).eqSymm
        (residue_determinant_at q T D U B m l hl).eqSymm) (.eqRefl q)))
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let S' := Syn.shift S
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let s : PTm (k+1) := var 0
  have se := sign_body_at (Γ := Δ) q' T' D' U' S' m' s
  have sa := sign_body_at (Γ := Δ) q' T' D' U' A' m' s
  have sb := sign_body_at (Γ := Δ) q' T' D' U' B' m' s
  have pe := product_body_at (Γ := Δ) q' T' D' U' S' m' s
  have pa := product_body_at (Γ := Δ) q' T' D' U' A' m' s
  have pb := product_body_at (Γ := Δ) q' T' D' U' B' m' s
  have sum : Δ ⊢[PRAAx] sumVector q' D' (productTerm q' T' D' U' A' m' s) (productTerm q' T' D' U' B' m' s) ≐
      sumVector q' D' (inst2 productBody s (termsData q' T' D' U' A' m'))
        (inst2 productBody s (termsData q' T' D' U' B' m')) := by
    ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q', .eqRefl D', pa.eqSymm, pb.eqSymm]
  have split := pe.eqTrans ((h.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt s (Syn.shift (count m)))).eqTrans sum)
  have all := Prf.andI (se.eqTrans sa.eqSymm) (Prf.andI (se.eqTrans sb.eqSymm) split)
  simpa only [Δ, X, Y, Z, q', T', D', U', S', A', B', m', s, Syn.shift, subst_termsData] using all

private def rowAdditionAt (q D S A B m r i : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift m) ⟶
    factorAddition (Syn.shift q) (Syn.shift D) (Syn.shift r) (Syn.shift i)
      (cell (Syn.shift S) (Syn.shift i) (var 0))
      (cell (Syn.shift A) (Syn.shift i) (var 0))
      (cell (Syn.shift B) (Syn.shift i) (var 0)))

ipra_subst rowAdditionAt [subst_factorAddition, subst_cell, Syn.subst_shift, Syn.shift_subst]

/-- The first matrix is the entrywise residue sum of the other two
at row `r`. All three matrices agree away from that row. -/
def rowAddition (q D S A B m r : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift m) ⟶ rowAdditionAt (Syn.shift q) (Syn.shift D)
    (Syn.shift S) (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift r) (var 0))

ipra_subst rowAddition [subst_rowAdditionAt, Syn.subst_shift, Syn.shift_subst]

theorem row_addition_at (q D S A B m r i j : PTm k)
    (h : Γ ⊢[PRAAx] rowAddition q D S A B m r)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] factorAddition q D r i (cell S i j) (cell A i j) (cell B i j) := by
  have row : Γ ⊢[PRAAx] lt i m ⟶ rowAdditionAt q D S A B m r i := by
    ipra_simpa_inst [rowAddition, Fm.subst_imp, subst_lt, subst_rowAdditionAt] using Prf.allE i h
  have column : Γ ⊢[PRAAx] lt j m ⟶ factorAddition q D r i (cell S i j) (cell A i j) (cell B i j) := by
    ipra_simpa_inst [rowAdditionAt, Fm.subst_imp, subst_lt, subst_factorAddition, subst_cell] using
      Prf.allE j (row.impE hi)
  exact column.impE hj

private theorem retained_preimage (m s r : PTm k)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hr : Γ ⊢[PRAAx] lt r m) :
    let w := wordCode m s
    Γ ⊢[PRAAx] lt (preimage m w r) m ⋏ digit m w (preimage m w r) ≐ r :=
  preimage_spec m _ r (retained_bound m s hs)
    ((checker_reflection m _).iffMpr (retained_valid m s hs)) hr

private theorem row_factor_addition (q D S A B m r s j : PTm k)
    (h : Γ ⊢[PRAAx] rowAddition q D S A B m r)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt j m) :
    let w := wordCode m s
    Γ ⊢[PRAAx] factorAddition q D (preimage m w r) j
      (factorTerm S m w j) (factorTerm A m w j) (factorTerm B m w j) := by
  let w := wordCode m s
  let p := preimage m w r
  have found := retained_preimage m s r hs hr
  have valid := (checker_reflection m w).iffMpr (retained_valid m s hs)
  have column := row_addition_at q D S A B m r (digit m w j) j h (digit_bound m w j hj) hj
  refine .andI (.impI ?_) (.impI ?_)
  · exact column.andE₁.wk.impE
      ((digit_congr (.eqRefl m) (.eqRefl w) (Prf.hyp0 : (j ≐ p) :: Γ ⊢[PRAAx] j ≐ p)).eqTrans found.andE₂.wk)
  · have away : neg (j ≐ p) :: Γ ⊢[PRAAx] neg (digit m w j ≐ r) := by
      refine .impI (.impE Prf.hyp0.wk ?_)
      exact digit_injective m w j p valid.wk.wk hj.wk.wk found.andE₁.wk.wk
        (Prf.hyp0.eqTrans found.andE₂.eqSymm.wk.wk)
    exact column.andE₂.wk.impE away

/-- The actual signed determinant of the coded residue matrix is
additive in the one indicated row. -/
theorem residue_determinant_row_add_at (q T D U S A B m r l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) (hr : Γ ⊢[PRAAx] lt r m)
    (h : Γ ⊢[PRAAx] rowAddition q D S A B m r) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U S m) l ≐
      rem (entry (residueDeterminant q T D U A m) l + entry (residueDeterminant q T D U B m) l) q := by
  refine residue_determinant_add_terms_at q T D U S A B m l hq hl (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let S' := Syn.shift S
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let r' := Syn.shift r
  let s : PTm (k+1) := var 0
  let p := preimage m' (wordCode m' s) r'
  have hs : Δ ⊢[PRAAx] lt s (count m') := by
    simpa only [Δ, m', s, Syn.shift, subst_count] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (count m)))
  have hq' : Δ ⊢[PRAAx] le one q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
  have hr' : Δ ⊢[PRAAx] lt r' m' := by
    simpa only [Δ, r', m', Fm.shift, Syn.shift, subst_lt] using hr.shift.wk
  have h' : Δ ⊢[PRAAx] rowAddition q' D' S' A' B' m' r' := by
    simpa only [Δ, q', D', S', A', B', m', r', Fm.shift, Syn.shift, subst_rowAddition] using h.shift.wk
  refine product_term_one_factor_add q' T' D' U' S' A' B' m' s p hq'
    (retained_preimage m' s r' hs hr').andE₁ (.allI (.impI ?_))
  let Λ := lt (var 0) (Syn.shift m') :: Δ.map Fm.shift
  have hs' : Λ ⊢[PRAAx] lt (Syn.shift s) (count (Syn.shift m')) := by
    simpa only [Λ, Fm.shift, Syn.shift, subst_lt, subst_count] using hs.shift.wk
  have hr'' : Λ ⊢[PRAAx] lt (Syn.shift r') (Syn.shift m') := by
    simpa only [Λ, Fm.shift, Syn.shift, subst_lt] using hr'.shift.wk
  have h'' : Λ ⊢[PRAAx] rowAddition (Syn.shift q') (Syn.shift D') (Syn.shift S')
      (Syn.shift A') (Syn.shift B') (Syn.shift m') (Syn.shift r') := by
    simpa only [Λ, Fm.shift, Syn.shift, subst_rowAddition] using h'.shift.wk
  have atWord := row_factor_addition _ _ _ _ _ _ _ _ (var 0) h'' hr'' hs'
    (Prf.hyp0 : Λ ⊢[PRAAx] lt (var 0) (Syn.shift m'))
  simpa only [Λ, Δ, p, factorTerm, Syn.shift, subst_preimage, subst_wordCode] using atWord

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

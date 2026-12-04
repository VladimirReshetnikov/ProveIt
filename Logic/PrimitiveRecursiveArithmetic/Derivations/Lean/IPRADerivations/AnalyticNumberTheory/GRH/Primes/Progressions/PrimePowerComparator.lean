import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.FirstLayerPhi
import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds

/-!
# Divisor decomposition of the gcd comparator in iPRA

A supplied cutoff list has one pair (p,a) for each prime power a with
base p. Reindex the exact gcd product over the list by divisor
moduli. Each column is precisely the product of bases in that
progression, raised to the totient of its modulus.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerComparator

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The row factor at the prime power a with base p. -/
def gcdFactor (p a m : PTm n) : PTm n := pw p (gcd m (monus a one))

/-- The source divisibility indicator adds the base only in the selected progression. -/
def progressionFactor (p a r : PTm n) : PTm n := pw p (eqb (rem (monus a one) r) zero)

def divisorWeight (m r : PTm n) : PTm n := eqb (rem m r) zero * phi r

@[simp] theorem subst_gcdFactor {k : ℕ} (σ : Fin n → PTm k) (p a m : PTm n) :
    Syn.subst σ (gcdFactor p a m) = gcdFactor (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ m) := by
  simp only [gcdFactor, pw, subst_ap2, gcd, subst_ex2,
    LeanProofs.IPRA.PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
ipra_subst progressionFactor [pw, rem, subst_eqb]
ipra_subst divisorWeight [rem, phi, subst_eqb]

private def matrixBody : PTm 3 :=
  let x := var 2
  let p := fstT (entry (fstT x) (var 0))
  let a := sndT (entry (fstT x) (var 0))
  pw (progressionFactor p a (var 1)) (divisorWeight (sndT x) (var 1))

private theorem cell_at (i r R m : PTm n) :
    Γ ⊢[PRAAx] inst3 matrixBody i r (pairT R m) ≐
      pw (progressionFactor (fstT (entry R i)) (sndT (entry R i)) r) (divisorWeight m r) := by
  simp only [inst3, matrixBody, subst_ap2, pw, subst_progressionFactor, subst_divisorWeight,
    subst_fstT, subst_sndT, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (pw (progressionFactor (fstT (entry (var 0) (var 2)))
    (sndT (entry (var 0) (var 2))) (var 3)) (divisorWeight (var 1) (var 3)) : PTm 4)
    with [fst_pair R m, snd_pair R m, .eqRefl i, .eqRefl r]

private theorem cell_base_power (i r R m : PTm n) :
    Γ ⊢[PRAAx] inst3 matrixBody i r (pairT R m) ≐
      pw (fstT (entry R i)) (inst2 GcdPhiSum.gB r (pairT m (monus (sndT (entry R i)) one))) := by
  let t := eqb (rem (monus (sndT (entry R i)) one) r) zero
  let w := eqb (rem m r) zero
  let p := fstT (entry R i)
  have h : Γ ⊢[PRAAx] t * (w * phi r) ≐ inst2 GcdPhiSum.gB r (pairT m (monus (sndT (entry R i)) one)) :=
    ((mul_assoc t w (phi r)).eqSymm.eqTrans (congrMul (mul_comm _ _) (.eqRefl _))).eqTrans
      (GcdPhiSum.gB_at r m (monus (sndT (entry R i)) one)).eqSymm
  exact (cell_at i r R m).eqTrans
    ((pw_pow p t (w * phi r)).eqTrans (congrAp2 powF h (.eqRefl _)))

/-- Read the gcd factor from one row of the compiled table. -/
def gcdRow : PTm 2 :=
  let a := entry (fstT (var 1)) (var 0)
  gcdFactor (fstT a) (sndT a) (sndT (var 1))

/-- The cutoff gcd product, on the exact list of retained prime powers. -/
def comparatorProduct (R m N : PTm n) : PTm n := ap2 (prodF gcdRow) N (pairT R m)

/-- The same rectangular product with the divisor parameter outermost. -/
def divisorProducts (R m N : PTm n) : PTm n :=
  ap2 (prodF (colProdB matrixBody)) (succ m) (pairT N (pairT R m))

theorem gcd_row_at (i R m : PTm n) :
    Γ ⊢[PRAAx] inst2 gcdRow i (pairT R m) ≐ gcdFactor (fstT (entry R i)) (sndT (entry R i)) m := by
  simp only [inst2, gcdRow, subst_gcdFactor, subst_fstT, subst_sndT, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (gcdFactor (fstT (entry (var 0) (var 2))) (sndT (entry (var 0) (var 2))) (var 1) : PTm 3)
    with [fst_pair R m, snd_pair R m, .eqRefl i]

private theorem modulus_row (i R m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ap2 (prodF (rowB matrixBody)) (succ m) (pairT i (pairT R m)) ≐
      gcdFactor (fstT (entry R i)) (sndT (entry R i)) m := by
  let a := monus (sndT (entry R i)) one
  let p := fstT (entry R i)
  have hpow : Γ ⊢[PRAAx] ap2 (prodF (rowB matrixBody)) (succ m) (pairT i (pairT R m)) ≐
      pw p (ap2 (sumF GcdPhiSum.gB) (succ m) (pairT m a)) := by
    refine prod_pw_of (rowB matrixBody) GcdPhiSum.gB (.allI (.impI ?_))
    rw [inst2_rowB, shift_pairT i (pairT R m), shift_pairT R m, shift_pairT m a]
    simp only [a,p,Syn.shift, subst_sndT, subst_fstT, subst_entry, LeanProofs.IPRA.PTm.subst_monus,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact (congrInst3 matrixBody (fst_pair (Syn.shift i) (pairT (Syn.shift R) (Syn.shift m)))
      (.eqRefl (var 0)) (snd_pair (Syn.shift i) (pairT (Syn.shift R) (Syn.shift m)))).eqTrans
        (cell_base_power (Syn.shift i) (var 0) (Syn.shift R) (Syn.shift m))
  exact hpow.eqTrans (congrAp2 powF (GcdPhiSum.gcd_phi_sum (Common.pos_of_one_le hm) (le_refl m)) (.eqRefl _))

/-- The full gcd comparator product decomposes into the divisor columns
of the literal prime-power matrix. -/
theorem comparator_product_eq_divisor_products (R m N : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] comparatorProduct R m N ≐ divisorProducts R m N := by
  unfold comparatorProduct divisorProducts
  refine (prod_congr_bounded gcdRow (rowProdB matrixBody) (pairT R m) (pairT (succ m) (pairT R m)) N
    (.allI (.impI ?_))).eqTrans (prod_fubini matrixBody N (succ m) (pairT R m))
  simp only [shift_pairT, shift_succ'']
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have row := modulus_row (Γ := Δ) (var 0) (Syn.shift R) (Syn.shift m) (Order.shift_one_le hm).wk
  have body := rowProdB_at (Γ := Δ) matrixBody (var 0) (succ (Syn.shift m)) (pairT (Syn.shift R) (Syn.shift m))
  exact (gcd_row_at (var 0) (Syn.shift R) (Syn.shift m)).eqTrans (row.eqSymm.eqTrans body.eqSymm)

private def progressionColumn : PTm 2 :=
  let a := entry (fstT (var 1)) (var 0)
  progressionFactor (fstT a) (sndT a) (sndT (var 1))

/-- A column of the prime-power progression product before multiplying by
the totient weight. -/
def progressionProduct (R r N : PTm n) : PTm n :=
  ap2 (prodF progressionColumn) N (pairT R r)

ipra_subst progressionProduct [subst_ap2, subst_pairT]

private theorem progression_at (i R r : PTm n) :
    Γ ⊢[PRAAx] inst2 progressionColumn i (pairT R r) ≐ progressionFactor
      (fstT (entry R i)) (sndT (entry R i)) r := by
  simp only [inst2, progressionColumn, subst_progressionFactor, subst_fstT, subst_sndT, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (progressionFactor (fstT (entry (var 0) (var 2))) (sndT (entry (var 0) (var 2))) (var 1) : PTm 3)
    with [fst_pair R r, snd_pair R r, .eqRefl i]

private def columnPower (R r m N : PTm n) : Fm PTm n :=
  ap2 (prodF (colB matrixBody)) N (pairT r (pairT R m)) ≐
    pw (progressionProduct R r N) (divisorWeight m r)

ipra_subst columnPower [pw, subst_ap2, subst_pairT, subst_divisorWeight, subst_progressionProduct]

private theorem column_power_closed : ([] : List (Fm PTm 4)) ⊢[PRAAx]
    columnPower (var 2) (var 1) (var 3) (var 0) := by
  ipra_ind [subst_columnPower]
  · unfold columnPower progressionProduct
    exact (prod_zero _ _).eqTrans ((congrAp2 powF (.eqRefl _) (prod_zero _ _)).eqTrans (pw_base_one _)).eqSymm
  · let R : PTm 4 := var 2
    let r : PTm 4 := var 1
    let m : PTm 4 := var 3
    let N : PTm 4 := var 0
    have factor : [columnPower R r m N] ⊢[PRAAx]
        inst2 (colB matrixBody) N (pairT r (pairT R m)) ≐
          pw (inst2 progressionColumn N (pairT R r)) (divisorWeight m r) := by
      rw [inst2_colB]
      exact ((congrInst3 matrixBody (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
        (cell_at N r R m)).eqTrans (congrAp2 powF (.eqRefl _) (progression_at N R r).eqSymm)
    unfold columnPower progressionProduct
    exact (prod_succ_inst _ _ _).eqTrans ((congrMul Prf.hyp0 factor).eqTrans
      ((pw_mul_bases _ _ _).eqSymm.eqTrans (congrAp2 powF (.eqRefl _) (prod_succ_inst _ _ _).eqSymm)))

private def weightedProgressionColumn : PTm 2 :=
  let R := fstT (var 1)
  let N := fstT (sndT (var 1))
  let m := sndT (sndT (var 1))
  pw (progressionProduct R (var 0) N) (divisorWeight m (var 0))

/-- Product of the prime-power progressions with the original divisor totient weights. -/
def progressionProducts (R m N : PTm n) : PTm n :=
  ap2 (prodF weightedProgressionColumn) (succ m) (pairT R (pairT N m))

private theorem weighted_column_at (R N m r : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedProgressionColumn r (pairT R (pairT N m)) ≐
      pw (progressionProduct R r N) (divisorWeight m r) := by
  simp only [inst2, weightedProgressionColumn, pw, subst_ap2, subst_progressionProduct, subst_divisorWeight,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (pw (progressionProduct (var 0) (var 3) (var 1)) (divisorWeight (var 2) (var 3)) : PTm 4)
    with [fst_pair R (pairT N m), (snd_pair R (pairT N m)).fstE, (snd_pair R (pairT N m)).sndE, .eqRefl r]

/-- The exact gcd product is the product of the progression products to
their divisor totient powers, uniformly in iPRA. -/
theorem comparator_product_eq_progression_products (R m N : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] comparatorProduct R m N ≐ progressionProducts R m N := by
  refine (comparator_product_eq_divisor_products R m N hm).eqTrans ?_
  unfold divisorProducts progressionProducts
  refine prod_congr_bounded (colProdB matrixBody) weightedProgressionColumn
    (pairT N (pairT R m)) (pairT R (pairT N m)) (succ m) (.allI (.impI ?_))
  simp only [shift_pairT]
  have h := inst (Γ := lt (var 0) (Syn.shift (succ m)) :: Γ.map Fm.shift)
    column_power_closed (![Syn.shift N, var 0, Syn.shift R, Syn.shift m] : Fin 4 → PTm (n+1))
  simp only [subst_columnPower, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact (colProdB_at matrixBody (var 0) (Syn.shift N) (pairT (Syn.shift R) (Syn.shift m))).eqTrans
    (h.eqTrans (weighted_column_at (Syn.shift R) (Syn.shift N) (Syn.shift m) (var 0)).eqSymm)

open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_ap2 eval_mul eval_succ eval_var eval_inst2 eval_monus eval_pw eval_zero)
open StandardGaussianFiniteFolds (eval_numeral)

/-- Read a compiled natural product as the corresponding finite product. -/
theorem eval_prodF (F : PTm 2) (N z : PTm n) (e : Fin n → ℕ) :
    termValue (ap2 (prodF F) N z) e = ∏ i ∈ Finset.range (termValue N e), termValue F ![i,termValue z e] := by
  rw [eval_ap2]
  generalize termValue z e = w
  generalize termValue N e = k
  induction k with
  | zero =>
    have h := StandardArithmetic.eval_eq (fun _ : Fin 1 => w) (prod_zero F (var 0 : PTm 1))
    simpa only [eval_ap2, eval_zero, eval_succ, eval_var, Finset.range_zero, Finset.prod_empty, Nat.zero_add] using h
  | succ k ih =>
    have h := StandardArithmetic.eval_eq ![k,w] (prod_succ_inst F (var 0 : PTm 2) (var 1))
    simpa only [eval_ap2, eval_mul, eval_succ, eval_var, eval_inst2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Finset.prod_range_succ, ih] using h

/-- Read the actual comparator on a coded table of positive prime powers. -/
theorem read_comparator_product (R m N : PTm n) (e : Fin n → ℕ)
    (h : ∀ i < termValue N e, 1 < termValue (sndT (entry R (num i))) e) :
    termValue (comparatorProduct R m N) e =
      ∏ i ∈ Finset.range (termValue N e),
        (termValue (fstT (entry R (num i))) e) ^ (termValue m e).gcd (termValue (sndT (entry R (num i))) e - 1) := by
  unfold comparatorProduct
  rw [eval_prodF]
  apply Finset.prod_congr rfl
  intro i hi
  have eq := (eval_inst2 gcdRow (num i) (pairT R m) e).symm
  rw [eval_numeral] at eq
  rw [eq, StandardArithmetic.eval_eq e (gcd_row_at (num i) R m)]
  simp only [gcdFactor, eval_pw]
  have hpos : 0 < termValue (monus (sndT (entry R (num i))) one) e := by
    rw [eval_monus]
    exact Nat.sub_pos_of_lt (h i (Finset.mem_range.mp hi))
  rw [StandardEuclideanReading.eval_gcd _ _ _ hpos, eval_monus]
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerComparator

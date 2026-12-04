import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeMask
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrection
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.GaussianRationalRectangularProduct

/-!
# The finite correction product along the prime-step chain

Use one sample table for the whole chain. In the rectangular product
with edge and prime indices, an edge uses at most one prime slot.
After transposing, the exponent of each slot is its first-introduction
multiplicity, which is the difference of the endpoint correction bits.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP isP_of_prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)
open GaussianRationalFiniteProduct (qprod product_zero product_succ product_index_congr product_canonical
  product_split offset_at product_congr_bounded)
open GaussianRationalProductAlgebra (oneTerms product_one_of_terms)
open GaussianRationalRectangularProduct (row row_at row_succ rectangle rectangle_at rectangleBody rowBody swap swap_at transpose)
open GaussianRationalHorner (qmul qzero canonical)
open GaussianRationalMetric (qsub qsub_canonical subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qone qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalReciprocal (power powerF power_zero power_canonical subst_power)
open GaussianRationalPowerAlgebra (power_add qmul_commutative power_one)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianEulerCorrection (correction factor factor_at factor_inactive factor_active mask_cases)
open ChangedLevelPrimeChain (level edge edge_le_target subst_level subst_edge)
open ChangedLevelPrimeMask (mask firstPrimeBit introductions introductions_succ introduction_count
  subst_mask subst_firstPrimeBit subst_introductions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The source modulus, quotient, and shared sample table for the edge fold. -/
def chainData (q m Z : PTm n) : PTm n := pairT q (pairT m Z)

private def base (p Z : PTm n) : PTm n := qsub qone (entry Z p)

ipra_subst chainData
ipra_subst base [subst_qsub,subst_entry]

private def cell : PTm 3 :=
  power (base (var 1) (sndT (sndT (var 2))))
    (firstPrimeBit (var 1) (level (fstT (var 2)) (fstT (sndT (var 2))) (var 0))
      (edge (fstT (sndT (var 2))) (var 0)))

/-- The source sample at the actual prime multiplier, selected only
when that prime first enters the chain. -/
def edgeFactor (i q m Z : PTm n) : PTm n :=
  power (base (edge m i) Z) (firstPrimeBit (edge m i) (level q m i) (edge m i))

/-- The factor at an edge, using the same packed data as the full fold. -/
def chainBody : PTm 2 :=
  edgeFactor (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def chainProduct (q m Z : PTm n) : PTm n := qprod chainBody m (chainData q m Z)

private def maskFactor (p q m Z : PTm n) : PTm n :=
  power (base p Z) (monus (mask p (q*m)) (mask p q))

private def maskBody : PTm 2 :=
  maskFactor (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- Product on precisely the prime slots newly selected by the
original correction mask. -/
def maskProduct (q m Z : PTm n) : PTm n := qprod maskBody (succ (q*m)) (chainData q m Z)

ipra_subst edgeFactor
ipra_subst chainProduct
ipra_subst maskFactor
ipra_subst maskProduct

private theorem cell_at (i p q m Z : PTm n) :
    Γ ⊢[PRAAx] inst3 cell i p (chainData q m Z) ≐
      power (base p Z) (firstPrimeBit p (level q m i) (edge m i)) := by
  have tail := snd_pair (Γ := Γ) q (pairT m Z)
  have eq := fst_pair (Γ := Γ) q (pairT m Z)
  have em := (congrFst tail).eqTrans (fst_pair m Z)
  have ez := (congrSnd tail).eqTrans (snd_pair m Z)
  ipra_congr (power (base (var 1) (var 4))
    (firstPrimeBit (var 1) (level (var 2) (var 3) (var 0)) (edge (var 3) (var 0))) : PTm 5)
    with [.eqRefl i,.eqRefl p,eq,em,ez] using
      [cell,chainData,inst3,subst_power,subst_base,subst_firstPrimeBit,subst_level,subst_edge]

theorem chain_at (i q m Z : PTm n) :
    Γ ⊢[PRAAx] inst2 chainBody i (chainData q m Z) ≐ edgeFactor i q m Z := by
  have tail := snd_pair (Γ := Γ) q (pairT m Z)
  ipra_congr (edgeFactor (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl i,fst_pair q (pairT m Z),(congrFst tail).eqTrans (fst_pair m Z),
      (congrSnd tail).eqTrans (snd_pair m Z)] using [chainBody,chainData,inst2,subst_edgeFactor]

/-- The exact product on the first (i) edges of the fixed
quotient chain and the fixed sample table. -/
def chainPrefix (q m Z i : PTm n) : PTm n := qprod chainBody i (chainData q m Z)

ipra_subst chainPrefix

theorem chain_prefix_zero (q m Z : PTm n) : Γ ⊢[PRAAx] chainPrefix q m Z zero ≐ qone :=
  product_zero chainBody (chainData q m Z)

theorem chain_prefix_succ (q m Z i : PTm n) :
    Γ ⊢[PRAAx] chainPrefix q m Z (succ i) ≐ qmul (chainPrefix q m Z i) (edgeFactor i q m Z) :=
  (product_succ chainBody i (chainData q m Z)).eqTrans (qmul_congr (.eqRefl _) (chain_at i q m Z))

theorem chain_prefix_end (q m Z : PTm n) :
    Γ ⊢[PRAAx] chainPrefix q m Z m ≐ chainProduct q m Z :=
  .eqRefl _

theorem edge_factor_repeated (i q m Z : PTm n)
    (h : Γ ⊢[PRAAx] mask (edge m i) (level q m i) ≐ one) :
    Γ ⊢[PRAAx] edgeFactor i q m Z ≐ qone := by
  have ex : Γ ⊢[PRAAx] firstPrimeBit (edge m i) (level q m i) (edge m i) ≐ zero :=
    mul_eq_zero_of_right ((congrMonus (.eqRefl one) h).eqTrans (monus_self one))
  exact (congrAp2 powerF ex (.eqRefl (base (edge m i) Z))).eqTrans (power_zero _)

theorem edge_factor_padding (i q m Z : PTm n)
    (h : Γ ⊢[PRAAx] edge m i ≐ one) :
    Γ ⊢[PRAAx] edgeFactor i q m Z ≐ qone := by
  let d := edge m i
  have off : Γ ⊢[PRAAx] isP d ≐ zero := by
    refine .orE (isP_01 d) Prf.hyp0 ?_
    exact lt_irrefl one _ (lt_congr (.eqRefl one) h.wk (prime_of_isP Prf.hyp0).andE₁)
  have ex : Γ ⊢[PRAAx] firstPrimeBit d (level q m i) d ≐ zero :=
    mul_eq_zero_of_left (mul_eq_zero_of_left off)
  exact (congrAp2 powerF ex (.eqRefl (base d Z))).eqTrans (power_zero _)

theorem edge_factor_fresh (i q m Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime (edge m i))
    (h : Γ ⊢[PRAAx] mask (edge m i) (level q m i) ≐ zero) :
    Γ ⊢[PRAAx] edgeFactor i q m Z ≐ qsub qone (entry Z (edge m i)) := by
  let d := edge m i
  have ex : Γ ⊢[PRAAx] firstPrimeBit d (level q m i) d ≐ one :=
    (congrMul (congrMul (isP_of_prime hp) (eqb_of_eq (.eqRefl d)))
      ((congrMonus (.eqRefl one) h).eqTrans (monus_zero one))).eqTrans (by ipra_ring)
  exact (congrAp2 powerF ex (.eqRefl (base d Z))).eqTrans (power_one _ (qsub_canonical _ _))

private theorem mask_at (p q m Z : PTm n) :
    Γ ⊢[PRAAx] inst2 maskBody p (chainData q m Z) ≐ maskFactor p q m Z := by
  have tail := snd_pair (Γ := Γ) q (pairT m Z)
  ipra_congr (maskFactor (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl p,fst_pair q (pairT m Z),(congrFst tail).eqTrans (fst_pair m Z),
      (congrSnd tail).eqTrans (snd_pair m Z)] using [maskBody,chainData,inst2,subst_maskFactor]

private theorem at_other_slot (i p q m Z : PTm n) (hne : Γ ⊢[PRAAx] neg (p ≐ edge m i)) :
    Γ ⊢[PRAAx] inst3 cell i p (chainData q m Z) ≐ qone := by
  have ex : Γ ⊢[PRAAx] firstPrimeBit p (level q m i) (edge m i) ≐ zero :=
    mul_eq_zero_of_left (mul_eq_zero_of_right (eqb_of_ne hne))
  exact (cell_at i p q m Z).eqTrans
    ((congrAp2 powerF ex (.eqRefl _)).eqTrans (power_zero _))

private theorem row_prefix_one (i q m Z : PTm n) :
    Γ ⊢[PRAAx] row cell i (edge m i) (chainData q m Z) ≐ qone := by
  apply product_one_of_terms
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let p : PTm (n+1) := var 0
  let d := edge (sh m) (sh i)
  let Δ := lt p d :: Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] lt p d := Prf.hyp0
  have ne : Δ ⊢[PRAAx] neg (p ≐ d) :=
    .impI (lt_irrefl d _ (lt_congr Prf.hyp0 (.eqRefl d) h.wk))
  have read := (row_at (Γ := Δ) cell (sh i) p (chainData (sh q) (sh m) (sh Z))).eqTrans
    (at_other_slot (sh i) p (sh q) (sh m) (sh Z) ne)
  simpa only [oneTerms,Δ,p,d,sh,Syn.shift,subst_edge,subst_chainData,subst_pairT] using read

private theorem row_suffix_one (i q m Z N : PTm n) :
    Γ ⊢[PRAAx] qprod (offB (rowBody cell)) N (pairT (succ (edge m i)) (pairT i (chainData q m Z))) ≐ qone := by
  apply product_one_of_terms
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let j : PTm (n+1) := var 0
  let d := edge (sh m) (sh i)
  let Δ := lt j (sh N) :: Γ.map Fm.shift
  let p := succ d+j
  have gt : Δ ⊢[PRAAx] lt d p := le_trans (le_refl (succ d)) (le_add_right (succ d) j)
  have ne : Δ ⊢[PRAAx] neg (p ≐ d) :=
    .impI (lt_irrefl d _ (lt_congr (.eqRefl d) Prf.hyp0 gt.wk))
  let x := chainData (sh q) (sh m) (sh Z)
  have read := (offset_at (Γ := Δ) (rowBody cell) (succ d) j (pairT (sh i) x)).eqTrans
    ((row_at cell (sh i) p x).eqTrans (at_other_slot (sh i) p (sh q) (sh m) (sh Z) ne))
  simpa only [oneTerms,Δ,j,d,p,sh,x,Syn.shift,subst_edge,subst_chainData,subst_pairT,ConciseIPRA.PTm.subst_succ] using read

private theorem edge_row (i q m Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] row cell i (succ (q*m)) (chainData q m Z) ≐ edgeFactor i q m Z := by
  let d := edge m i
  let x := pairT i (chainData q m Z)
  let N := succ (q*m)
  let M := monus N (succ d)
  have e : Γ ⊢[PRAAx] N ≐ succ d+M := eq_add_of_le (Order.succ_le_succ (edge_le_target q m i hq hm))
  have localEq := (cell_at (Γ := Γ) i d q m Z)
  have left : Γ ⊢[PRAAx] row cell i (succ d) (chainData q m Z) ≐ edgeFactor i q m Z :=
    (row_succ cell i d _).eqTrans ((qmul_congr (row_prefix_one i q m Z) localEq).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (power_canonical _ _))))
  exact (product_index_congr (rowBody cell) e (.eqRefl x)).eqTrans
    ((product_split (rowBody cell) (succ d) M x).eqTrans
      ((qmul_congr left (row_suffix_one i q m Z M)).eqTrans (qmul_one_right _ (power_canonical _ _))))

private def columnLaw (p q m Z i : PTm n) : Fm PTm n :=
  row (swap cell) p i (chainData q m Z) ≐ power (base p Z) (introductions p q m i)

ipra_subst columnLaw [GaussianRationalRectangularProduct.subst_row,subst_power]

private theorem column_power (p q m Z i : PTm n) : Γ ⊢[PRAAx] columnLaw p q m Z i := by
  let sh (v : PTm n) := Syn.shift v
  let P := columnLaw (sh p) (sh q) (sh m) (sh Z) (var 0)
  suffices out : Γ ⊢[PRAAx] P.subst (Syn.inst i) by
    simpa only [P,sh,subst_columnLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using out
  refine qfIndUpTo (P := P) i (by simp [P,columnLaw,Fm.QF]) ?_ ?_
  · have z : Γ ⊢[PRAAx] introductions p q m zero ≐ zero := sum_zero _ _
    have e : Γ ⊢[PRAAx] columnLaw p q m Z zero :=
      (product_zero _ _).eqTrans (((congrAp2 powerF z (.eqRefl _)).eqTrans (power_zero _)).eqSymm)
    simpa only [P,sh,subst_columnLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using e
  · refine .impI ?_
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh i) :: P :: Γ.map Fm.shift
    let v := base (sh p) (sh Z)
    let ex := firstPrimeBit (sh p) (level (sh q) (sh m) j) (edge (sh m) j)
    have prev : Δ ⊢[PRAAx] columnLaw (sh p) (sh q) (sh m) (sh Z) j := Prf.hyp1
    have next := (congrAp2 powerF (introductions_succ (Γ := Δ) (sh p) (sh q) (sh m) j) (.eqRefl v)).eqTrans
      (power_add v (introductions (sh p) (sh q) (sh m) j) ex)
    have atj : Δ ⊢[PRAAx] inst3 (swap cell) (sh p) j (chainData (sh q) (sh m) (sh Z)) ≐ power v ex := by
      simpa only [swap_at] using cell_at (Γ := Δ) j (sh p) (sh q) (sh m) (sh Z)
    have e : Δ ⊢[PRAAx] columnLaw (sh p) (sh q) (sh m) (sh Z) (succ j) :=
      (row_succ (swap cell) (sh p) j (chainData (sh q) (sh m) (sh Z))).eqTrans
        ((qmul_congr prev atj).eqTrans next.eqSymm)
    simpa only [P,Δ,sh,j,subst_columnLaw,Syn.subst_var,Syn.repl_zero,subst_repl_shift] using e

theorem chain_product_reindex (q m Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] chainProduct q m Z ≐ maskProduct q m Z := by
  let N := succ (q*m)
  let x := chainData q m Z
  have along : Γ ⊢[PRAAx] chainProduct q m Z ≐ rectangle cell m N x := by
    apply product_congr_bounded
    refine .allI (.impI ?_)
    let sh (v : PTm n) := Syn.shift v
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh m) :: Γ.map Fm.shift
    let N' := succ (sh q*sh m)
    let x' := chainData (sh q) (sh m) (sh Z)
    have e := (chain_at (Γ := Δ) j (sh q) (sh m) (sh Z)).eqTrans
      ((edge_row j (sh q) (sh m) (sh Z) (Order.shift_one_le hq).wk (Order.shift_one_le hm).wk).eqSymm.eqTrans
        (rectangle_at cell j N' x').eqSymm)
    simpa only [Δ,sh,j,N,N',x,x',Syn.shift,subst_chainData,subst_pairT,PTm.subst_mul,
      ConciseIPRA.PTm.subst_succ] using e
  have across : Γ ⊢[PRAAx] rectangle (swap cell) N m x ≐ maskProduct q m Z := by
    apply product_congr_bounded
    refine .allI (.impI ?_)
    let sh (v : PTm n) := Syn.shift v
    let p : PTm (n+1) := var 0
    let Δ := lt p (sh N) :: Γ.map Fm.shift
    let x' := chainData (sh q) (sh m) (sh Z)
    have e := (rectangle_at (Γ := Δ) (swap cell) p (sh m) x').eqTrans
      ((column_power p (sh q) (sh m) (sh Z) (sh m)).eqTrans
        ((congrAp2 powerF (introduction_count p (sh q) (sh m) (Order.shift_one_le hm).wk) (.eqRefl _)).eqTrans
          (mask_at p (sh q) (sh m) (sh Z)).eqSymm))
    simpa only [Δ,sh,p,N,x,x',Syn.shift,subst_chainData,subst_pairT] using e
  exact along.eqTrans ((transpose cell m N x).eqTrans across)

private theorem mask_factor_eq_correction (p q m Z : PTm n)
    (sourceZero : Γ ⊢[PRAAx] mask p q ≐ one ⟶ entry Z p ≐ qzero) :
    Γ ⊢[PRAAx] maskFactor p q m Z ≐ factor (q*m) p (entry Z p) := by
  let Q := q*m
  let z := entry Z p
  refine .orE (mask_cases Q p) ?_ ?_
  · let Δ := (mask p Q ≐ zero) :: Γ
    have off : Δ ⊢[PRAAx] mask p Q ≐ zero := Prf.hyp0
    have ex := (congrMonus off (.eqRefl (mask p q))).eqTrans (zero_monus _)
    exact ((congrAp2 powerF ex (.eqRefl (base p Z))).eqTrans (power_zero _)).eqTrans
      (factor_inactive Q p z off).eqSymm
  · let Δ := (mask p Q ≐ one) :: Γ
    have on : Δ ⊢[PRAAx] mask p Q ≐ one := Prf.hyp0
    refine .orE (mask_cases q p) ?_ ?_
    · let E := (mask p q ≐ zero) :: Δ
      have ex : E ⊢[PRAAx] monus (mask p Q) (mask p q) ≐ one :=
        (congrMonus on.wk Prf.hyp0).eqTrans (monus_zero one)
      exact ((congrAp2 powerF ex (.eqRefl (base p Z))).eqTrans (power_one _ (qsub_canonical _ _))).eqTrans
        (factor_active Q p z on.wk).eqSymm
    · let E := (mask p q ≐ one) :: Δ
      have ex : E ⊢[PRAAx] monus (mask p Q) (mask p q) ≐ zero :=
        (congrMonus on.wk Prf.hyp0).eqTrans (monus_self one)
      have localEq : E ⊢[PRAAx] base p Z ≐ qone :=
        (qsub_congr (.eqRefl qone) (.impE sourceZero.wk.wk Prf.hyp0)).eqTrans
          (qsub_zero_right _ qone_canonical)
      exact ((congrAp2 powerF ex (.eqRefl (base p Z))).eqTrans (power_zero _)).eqTrans
        (((factor_active Q p z on.wk).eqTrans localEq).eqSymm)

/-- With source-prime slots identically zero, the chain product on the
shared table is exactly the original Euler correction fold. -/
theorem chain_product_eq_correction (q m Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (sourceZero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ (q*m))) ⟶
      mask (var 0) (Syn.shift q) ≐ one ⟶ entry (Syn.shift Z) (var 0) ≐ qzero)) :
    Γ ⊢[PRAAx] chainProduct q m Z ≐ correction (q*m) Z := by
  refine (chain_product_reindex q m Z hq hm).eqTrans ?_
  unfold maskProduct correction
  apply product_congr_bounded
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let p : PTm (n+1) := var 0
  let Δ := lt p (sh (succ (q*m))) :: Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] mask p (sh q) ≐ one ⟶ entry (sh Z) p ≐ qzero :=
    .impE sourceZero.allOpen.wk Prf.hyp0
  have e := (mask_at p (sh q) (sh m) (sh Z)).eqTrans
    ((mask_factor_eq_correction p (sh q) (sh m) (sh Z) h).eqTrans
      (factor_at (sh q*sh m) (sh Z) p).eqSymm)
  simpa only [Δ,sh,p,chainData,Syn.shift,subst_pairT,PTm.subst_mul] using e

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeProduct

import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets

/-!
# The original right-box precision and rational root scan

The comparison precision is a term of the object language. The root scan
uses only comparisons of the actual Gaussian-rational translated roots
with the four rational edges of the certified box.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorRightScan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalIntegerNormalization (normalize)
open RationalArgmin (left rationalLE)
open QuarticTaylorBudgets (strictBinaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Bound on the quartic derivative on the actual contour rectangle. -/
def derivativeCap (m J : PTm n) : PTm n := num 256*qchP m*(one+num 128*(J+num 14))

def comparisonCost (m J D : PTm n) : PTm n := num 1024*D+num 8*pw D two*derivativeCap m J

def precision (m J D s : PTm n) : PTm n :=
  s+num 3+strictBinaryLength (num 4*D+comparisonCost m J D)

def leftEdge (L : PTm n) : PTm n :=
  normalize (ZT.ofNat (num 8*L+one)) (num 16*L)

def rightEdge : PTm n := normalize (ZT.ofNat (num 4)) one
def topEdge (H : PTm n) : PTm n := normalize (ZT.ofNat H) one
def bottomEdge (H : PTm n) : PTm n := normalize (⟨zero,H⟩ : ZT n) one

def excess (a b : PTm n) : PTm n := monus (left a b) (left b a)

/-- Zero exactly when a Gaussian-rational root belongs to the closed box. -/
def test (L H z : PTm n) : PTm n :=
  (excess (leftEdge L) (fstT z)+excess (fstT z) rightEdge)+
  (excess (bottomEdge H) (sndT z)+excess (sndT z) (topEdge H))

def inBox (L H z : PTm n) : Fm PTm n :=
  (rationalLE (leftEdge L) (fstT z) ⋏ rationalLE (fstT z) rightEdge) ⋏
  (rationalLE (bottomEdge H) (sndT z) ⋏ rationalLE (sndT z) (topEdge H))

def data (R L H : PTm n) : PTm n := pairT R (pairT L H)
def body : PTm 2 :=
  test (fstT (sndT (var 1))) (sndT (sndT (var 1))) (entry (fstT (var 1)) (var 0))

/-- Least offending root index, or the actual length on failure. -/
def scan (R L H : PTm n) : PTm n := Search.mu body (length R) (data R L H)

def scanF : PR 3 := PTm.toPR (scan (var 0) (var 1) (var 2) : PTm 3)

ipra_subst derivativeCap [LeanProofs.IPRA.PTm.subst_num,qchP]
ipra_subst comparisonCost [LeanProofs.IPRA.PTm.subst_num]
ipra_subst precision [LeanProofs.IPRA.PTm.subst_num,QuarticTaylorBudgets.subst_strictBinaryLength]
ipra_subst excess [RationalArgmin.subst_left]
ipra_subst leftEdge [LeanProofs.IPRA.PTm.subst_num,ZT.subst,ZT.ofNat]
ipra_subst rightEdge [LeanProofs.IPRA.PTm.subst_num,ZT.subst,ZT.ofNat]
ipra_subst topEdge [ZT.subst,ZT.ofNat]
ipra_subst bottomEdge [ZT.subst]
ipra_subst test
ipra_subst data
ipra_subst scan

private theorem add_zeros {a b : PTm n} (h : Γ ⊢[PRAAx] a+b ≐ zero) :
    Γ ⊢[PRAAx] a ≐ zero ⋏ (b ≐ zero) := by
  refine .andI ?_ ?_
  · exact le_antisymm (le_congr (.eqRefl _) h (le_add_right a b)) (zero_le _)
  · exact le_antisymm (le_congr (.eqRefl _) h (le_add_left b a)) (zero_le _)

theorem inBox_of_test_zero (L H z : PTm n) (h : Γ ⊢[PRAAx] test L H z ≐ zero) :
    Γ ⊢[PRAAx] inBox L H z := by
  have hs := add_zeros h
  exact .andI (add_zeros hs.andE₁) (add_zeros hs.andE₂)

theorem test_zero_of_inBox (L H z : PTm n) (h : Γ ⊢[PRAAx] inBox L H z) :
    Γ ⊢[PRAAx] test L H z ≐ zero := by
  have h₁ := congrAdd h.andE₁.andE₁ h.andE₁.andE₂
  have h₂ := congrAdd h.andE₂.andE₁ h.andE₂.andE₂
  exact (congrAdd h₁ h₂).eqTrans (by ipra_ring)

theorem body_at (R L H i : PTm n) : Γ ⊢[PRAAx]
    inst2 body i (data R L H) ≐ test L H (entry R i) := by
  have rhs : Γ ⊢[PRAAx] sndT (data R L H) ≐ pairT L H := snd_pair _ _
  have lhs : Γ ⊢[PRAAx] fstT (data R L H) ≐ R := fst_pair _ _
  simp only [inst2,body,subst_test,subst_fstT,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (test (var 0) (var 1) (entry (var 2) (var 3)) : PTm 4) with
    [(congrFst rhs).eqTrans (fst_pair L H),(congrSnd rhs).eqTrans (snd_pair L H),
      lhs,.eqRefl _]

theorem scan_at (R L H : PTm n) : Γ ⊢[PRAAx] ap3 scanF R L H ≐ scan R L H := by
  unfold scanF ap3
  refine (toPR_eq (Γ := Γ) (scan (var 0) (var 1) (var 2) : PTm 3)
    ![R,L,H]).eqTrans ?_
  rw [subst_scan]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem scan_bound (R L H : PTm n) : Γ ⊢[PRAAx] le (scan R L H) (length R) :=
  (Search.search_spec (f := body) (length R) zero (data R L H)).andE₁

theorem scan_hit (R L H : PTm n) (h : Γ ⊢[PRAAx] lt (scan R L H) (length R)) :
    Γ ⊢[PRAAx] inBox L H (entry R (scan R L H)) := by
  have ht := (Search.search_spec (Γ := Γ) (f := body) (length R) zero (data R L H)).andE₂.andE₁
  exact inBox_of_test_zero _ _ _ ((body_at R L H (scan R L H)).eqSymm.eqTrans (.impE ht h))

theorem scan_rejects_earlier (R L H i : PTm n) (hi : Γ ⊢[PRAAx] lt i (scan R L H)) :
    Γ ⊢[PRAAx] neg (inBox L H (entry R i)) := by
  have h := Search.search_minimal (f := body) hi
  exact .impI (.impE h.wk ((body_at R L H i).eqTrans (test_zero_of_inBox _ _ _ Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorRightScan

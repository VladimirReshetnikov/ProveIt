import IPRADerivations.Core.Pigeonhole
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum

/-! A bounded injection from an initial interval to itself admits a
primitive-recursive inverse. Appending the desired output forces its
preimage by the checked finite pigeonhole principle. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteInjectionInverse

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (boundedRange subst_boundedRange range_at inverseLaw contract permutation_sum mappedBody inst2_mappedBody)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum sum_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def distinctRow (f : PTm 2) (N x i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    ((inst2 f (Syn.shift i) (Syn.shift x) ≐ inst2 f (var 0) (Syn.shift x)) ⟶ Syn.shift i ≐ var 0))

ipra_subst distinctRow [subst_inst2,Syn.subst_shift,Syn.shift_subst]

/-- Object assertion that the fixed body is injective at the live indices. -/
def injective (f : PTm 2) (N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ distinctRow f (Syn.shift N) (Syn.shift x) (var 0))

ipra_subst injective [subst_distinctRow,Syn.subst_shift,Syn.shift_subst]

theorem injective_at (f : PTm 2) (N x i j : PTm n) (h : Γ ⊢[PRAAx] injective f N x)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) (he : Γ ⊢[PRAAx] inst2 f i x ≐ inst2 f j x) :
    Γ ⊢[PRAAx] i ≐ j := by
  have row : Γ ⊢[PRAAx] lt i N ⟶ distinctRow f N x i := by
    simpa only [injective,Fm.subst_imp,subst_lt,subst_distinctRow,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift] using h.allE i
  have v : Γ ⊢[PRAAx] lt j N ⟶ ((inst2 f i x ≐ inst2 f j x) ⟶ i ≐ j) := by
    simpa only [distinctRow,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift] using (Prf.impE row hi).allE j
  exact .impE (.impE v hj) he

private def extended (f : PTm 2) (N x y i : PTm n) : PTm n := sel (ltBit i N) (inst2 f i x) y

ipra_subst extended [sel,subst_ltBit,subst_inst2]

private def extendBody (f : PTm 2) : PTm 2 :=
  extended f (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private def appendData (N x y : PTm n) : PTm n := pairT N (pairT x y)

ipra_subst appendData [subst_pairT]

private theorem extended_at (f : PTm 2) (N x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (extendBody f) i (appendData N x y) ≐ extended f N x y i := by
  let d := appendData N x y
  have dn : Γ ⊢[PRAAx] fstT d ≐ N := fst_pair _ _
  have e : Γ ⊢[PRAAx] sndT d ≐ pairT x y := snd_pair _ _
  simp only [extendBody,inst2,subst_extended,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (extended f (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [dn,(congrFst e).eqTrans (fst_pair _ _),(congrSnd e).eqTrans (snd_pair _ _),.eqRefl i]
    using [subst_extended]

private theorem extended_live (f : PTm 2) (N x y i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 (extendBody f) i (appendData N x y) ≐ inst2 f i x :=
  (extended_at f N x y i).eqTrans (sel_one ((lt_bit_one_iff i N).iffMpr hi))

private theorem extended_after (f : PTm 2) (N x y i : PTm n) (hi : Γ ⊢[PRAAx] le N i) :
    Γ ⊢[PRAAx] inst2 (extendBody f) i (appendData N x y) ≐ y := by
  have out : Γ ⊢[PRAAx] ltBit i N ≐ zero := by
    refine .orE (lt_bit_cases i N) Prf.hyp0 ?_
    exact le_lt_absurd _ hi.wk ((lt_bit_one_iff i N).iffMp Prf.hyp0)
  exact (extended_at f N x y i).eqTrans (sel_zero out)

private theorem extended_range (f : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] boundedRange f N x) (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] Permutation.rangeAll (extendBody f) N (appendData N x y) := by
  refine .allI ?_
  let N' := Syn.shift N
  let x' := Syn.shift x
  let y' := Syn.shift y
  let i : PTm (n+1) := var 0
  have H : Γ.map Fm.shift ⊢[PRAAx] boundedRange f N' x' := by
    simpa only [N',x',Fm.shift,Syn.shift,subst_boundedRange] using h.shift
  have hy' : Γ.map Fm.shift ⊢[PRAAx] lt y' N' := Order.shift_lt hy
  have out : Γ.map Fm.shift ⊢[PRAAx] lt (inst2 (extendBody f) i (appendData N' x' y')) N' := by
    refine .orE (lt_or_le i N') ?_ ?_
    · exact lt_congr (extended_live f N' x' y' i Prf.hyp0).eqSymm (.eqRefl _) (range_at f N' x' i H.wk Prf.hyp0)
    · exact lt_congr (extended_after f N' x' y' i Prf.hyp0).eqSymm (.eqRefl _) hy'.wk
  simpa only [i,N',x',y',Syn.shift,subst_appendData] using out

/-- The index read from the pigeonhole collision against the appended target. -/
def preimage (f : PTm 2) (N x y : PTm n) : PTm n := phpI (extendBody f) N (appendData N x y)

private theorem subst_preimage {k : ℕ} (σ : Fin n → PTm k) (f : PTm 2) (N x y : PTm n) :
    Syn.subst σ (preimage f N x y) = preimage f (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [preimage,phpI,Pigeonhole.firstMatch,phpJ,Search.mu,subst_ap2,subst_pairT,subst_appendData,
    PTm.subst_succ]

theorem preimage_spec (f : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] boundedRange f N x) (inj : Γ ⊢[PRAAx] injective f N x) (hy : Γ ⊢[PRAAx] lt y N) :
    let i := preimage f N x y
    Γ ⊢[PRAAx] lt i N ⋏ (inst2 f i x ≐ y) := by
  let data := appendData N x y
  let i := preimage f N x y
  let j := phpJ (extendBody f) N data
  have hit := pigeonhole (extended_range f N x y h hy)
  have ij : Γ ⊢[PRAAx] lt i j := hit.andE₁
  have jN : Γ ⊢[PRAAx] le j N := hit.andE₂.andE₁
  have iN := lt_of_lt_of_le ij jN
  refine .andI iN (.orE (lt_or_eq_of_le jN) ?_ ?_)
  · have e := (extended_live f N x y i iN.wk).eqSymm.eqTrans
      (hit.andE₂.andE₂.wk.eqTrans (extended_live f N x y j Prf.hyp0))
    have same := injective_at f N x i j inj.wk iN.wk Prf.hyp0 e
    exact lt_irrefl i _ (lt_congr (.eqRefl i) same.eqSymm ij.wk)
  · have high : (j ≐ N) :: Γ ⊢[PRAAx] le N j := le_congr (.eqRefl _) (Prf.eqSymm Prf.hyp0) (le_refl _)
    exact (extended_live f N x y i iN.wk).eqSymm.eqTrans
      (hit.andE₂.andE₂.wk.eqTrans (extended_after f N x y j high))

/-- Read the original body when the bound is stored with its data. -/
def liftedBody (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (var 1))

theorem lifted_at (f : PTm 2) (N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftedBody f) i (pairT N x) ≐ inst2 f i x := by
  have e : inst2 (liftedBody f) i (pairT N x) = inst2 f i (sndT (pairT N x)) := by
    simp only [liftedBody,inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  rw [e]
  exact congrInst2 f (.eqRefl i) (snd_pair N x)

private def inverseBody (f : PTm 2) : PTm 2 := preimage f (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem inverse_body_at (f : PTm 2) (N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (inverseBody f) i (pairT N x) ≐ preimage f N x i := by
  simp only [inverseBody,inst2,subst_preimage,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (preimage f (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair N x,snd_pair N x,.eqRefl i] using [subst_preimage]

private theorem inverse_point (f : PTm 2) (N x i : PTm n) (h : Γ ⊢[PRAAx] boundedRange f N x)
    (inj : Γ ⊢[PRAAx] injective f N x) (hi : Γ ⊢[PRAAx] lt i N) :
    let d := pairT N x
    let k := inst2 (inverseBody f) i d
    Γ ⊢[PRAAx] lt k N ⋏ (inst2 (liftedBody f) k d ≐ i) := by
  let k := inst2 (inverseBody f) i (pairT N x)
  have e := inverse_body_at (Γ := Γ) f N x i
  have w := preimage_spec f N x i h inj hi
  exact .andI (lt_congr e.eqSymm (.eqRefl _) w.andE₁)
    ((lifted_at f N x k).eqTrans ((congrInst2 f e (.eqRefl x)).eqTrans w.andE₂))

private theorem shift_range (f : PTm 2) {N x : PTm n} (h : Γ ⊢[PRAAx] boundedRange f N x) :
    Γ.map Fm.shift ⊢[PRAAx] boundedRange f (Syn.shift N) (Syn.shift x) := by
  simpa only [Fm.shift,Syn.shift,subst_boundedRange] using h.shift

private theorem shift_inj (f : PTm 2) {N x : PTm n} (h : Γ ⊢[PRAAx] injective f N x) :
    Γ.map Fm.shift ⊢[PRAAx] injective f (Syn.shift N) (Syn.shift x) := by
  simpa only [Fm.shift,Syn.shift,subst_injective] using h.shift

private theorem lifted_range (f : PTm 2) (N x : PTm n) (h : Γ ⊢[PRAAx] boundedRange f N x) :
    Γ ⊢[PRAAx] boundedRange (liftedBody f) N (pairT N x) := by
  refine .allI (.impI ?_)
  rw [shift_pairT]
  exact lt_congr (lifted_at f (Syn.shift N) (Syn.shift x) (var 0)).eqSymm (.eqRefl _)
    (range_at f (Syn.shift N) (Syn.shift x) (var 0) (shift_range f h).wk Prf.hyp0)

private theorem inverse_contract (f : PTm 2) (N x : PTm n) (h : Γ ⊢[PRAAx] boundedRange f N x)
    (inj : Γ ⊢[PRAAx] injective f N x) :
    Γ ⊢[PRAAx] contract (liftedBody f) (inverseBody f) N (pairT N x) := by
  let N' := Syn.shift N
  let x' := Syn.shift x
  let d' := pairT N' x'
  let i : PTm (n+1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have h' : Δ ⊢[PRAAx] boundedRange f N' x' := (shift_range f h).wk
  have inj' : Δ ⊢[PRAAx] injective f N' x' := (shift_inj f inj).wk
  have hi : Δ ⊢[PRAAx] lt i N' := Prf.hyp0
  have right := inverse_point f N' x' i h' inj' hi
  have invRange : Γ ⊢[PRAAx] boundedRange (inverseBody f) N (pairT N x) := by
    refine .allI (.impI ?_)
    rw [shift_pairT]
    exact right.andE₁
  have invRight : Γ ⊢[PRAAx] inverseLaw (inverseBody f) (liftedBody f) N (pairT N x) := by
    refine .allI (.impI ?_)
    rw [shift_pairT]
    exact right.andE₂
  have invLeft : Γ ⊢[PRAAx] inverseLaw (liftedBody f) (inverseBody f) N (pairT N x) := by
    refine .allI (.impI ?_)
    rw [shift_pairT]
    let j := inst2 (liftedBody f) i d'
    let k := inst2 (inverseBody f) j d'
    have hj := lt_congr (lifted_at f N' x' i).eqSymm (.eqRefl _) (range_at f N' x' i h' hi)
    have v := inverse_point f N' x' j h' inj' hj
    exact injective_at f N' x' k i inj' v.andE₁ hi
      ((lifted_at f N' x' k).eqSymm.eqTrans (v.andE₂.eqTrans (lifted_at f N' x' i)))
  exact .andI (lifted_range f N x h) (.andI invRange (.andI invLeft invRight))

/-- Injectivity and range alone justify exact reindexing of a finite
Gaussian sum over an initial interval. -/
theorem sum_of_injection (f t : PTm 2) (N x : PTm n) (h : Γ ⊢[PRAAx] boundedRange f N x)
    (inj : Γ ⊢[PRAAx] injective f N x) :
    Γ ⊢[PRAAx] sum (mappedBody t f) N x ≐ sum t N x := by
  have c := inverse_contract f N x h inj
  have e := permutation_sum (liftedBody t) (liftedBody f) (inverseBody f) N (pairT N x)
    c.andE₁ c.andE₂.andE₁ c.andE₂.andE₂.andE₁ c.andE₂.andE₂.andE₂
  have right : Γ ⊢[PRAAx] sum (liftedBody t) N (pairT N x) ≐ sum t N x := by
    refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded (liftedBody t) t N (pairT N x) x (.allI (.impI ?_))
    rw [shift_pairT]
    exact lifted_at t (Syn.shift N) (Syn.shift x) (var 0)
  have left : Γ ⊢[PRAAx] sum (mappedBody (liftedBody t) (liftedBody f)) N (pairT N x) ≐ sum (mappedBody t f) N x := by
    refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded (mappedBody (liftedBody t) (liftedBody f)) (mappedBody t f) N (pairT N x) x (.allI (.impI ?_))
    rw [shift_pairT,inst2_mappedBody,inst2_mappedBody]
    have f' := lifted_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) f (Syn.shift N) (Syn.shift x) (var 0)
    exact (lifted_at t (Syn.shift N) (Syn.shift x) _).eqTrans (congrInst2 t f' (.eqRefl _))
  exact left.eqSymm.eqTrans (e.eqTrans right)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteInjectionInverse

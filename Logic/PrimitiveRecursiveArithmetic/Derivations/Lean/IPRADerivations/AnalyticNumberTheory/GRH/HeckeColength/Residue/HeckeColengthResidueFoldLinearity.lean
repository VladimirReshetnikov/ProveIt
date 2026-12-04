import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueAdd

/-!
# One-factor linearity of the literal residue product fold

The three prefixes agree before the replaced factor. From that
position onward their exact vector codes satisfy the residue sum
relation. The induction uses only the distributivity laws of the
literal contraction.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueFoldLinearity

open_ipra exports
open HeckeColengthResidueAdd (sumVector subst_sumVector product_vector_add_left product_vector_add_right)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector productFold subst_productFold product_fold_zero product_fold_succ)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem product_congr (q T D : PTm k) {A A' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D A' B' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q, .eqRefl T, .eqRefl D, ha, hb]

private theorem sum_congr (q D : PTm k) {A A' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] sumVector q D A B ≐ sumVector q D A' B' := by
  ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q, .eqRefl D, ha, hb]

private def prefixSplit (q D p i S A B : PTm k) : Fm PTm k :=
  (le i p ⟶ (S ≐ A) ⋏ (S ≐ B)) ⋏ (lt p i ⟶ S ≐ sumVector q D A B)

ipra_subst prefixSplit [subst_le, subst_lt, subst_sumVector]

private theorem split_step (q T D p i S A B f g h S' A' B' : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hPrefix : Γ ⊢[PRAAx] prefixSplit q D p i S A B)
    (hFactor : Γ ⊢[PRAAx] ((i ≐ p) ⟶ f ≐ sumVector q D g h) ⋏
      (neg (i ≐ p) ⟶ (f ≐ g) ⋏ (f ≐ h)))
    (hs : Γ ⊢[PRAAx] S' ≐ productVector q T D S f)
    (ha : Γ ⊢[PRAAx] A' ≐ productVector q T D A g)
    (hb : Γ ⊢[PRAAx] B' ≐ productVector q T D B h) :
    Γ ⊢[PRAAx] prefixSplit q D p (succ i) S' A' B' := by
  refine .andI (.impI ?_) (.impI ?_)
  · have before : le (succ i) p :: Γ ⊢[PRAAx] lt i p := Prf.hyp0
    have old := hPrefix.andE₁.wk.impE (le_of_lt before)
    have next := hFactor.andE₂.wk.impE (Common.ne_of_lt before)
    exact .andI (hs.wk.eqTrans ((product_congr q T D old.andE₁ next.andE₁).eqTrans ha.wk.eqSymm))
      (hs.wk.eqTrans ((product_congr q T D old.andE₂ next.andE₂).eqTrans hb.wk.eqSymm))
  · have le : lt p (succ i) :: Γ ⊢[PRAAx] le p i := Common.le_of_lt_succ Prf.hyp0
    refine .orE (lt_or_eq_of_le le) ?_ ?_
    · let Δ := lt p i :: lt p (succ i) :: Γ
      have past : Δ ⊢[PRAAx] lt p i := Prf.hyp0
      have old := hPrefix.andE₂.wk.wk.impE past
      have next := hFactor.andE₂.wk.wk.impE (Order.ne_symm (Common.ne_of_lt past))
      have mulS := hs.wk.wk.eqTrans (product_congr q T D old (.eqRefl f))
      have mulA := (product_congr q T D (.eqRefl A) next.andE₁).eqTrans ha.wk.wk.eqSymm
      have mulB := (product_congr q T D (.eqRefl B) next.andE₂).eqTrans hb.wk.wk.eqSymm
      exact mulS.eqTrans ((product_vector_add_left q T D A B f hq.wk.wk).eqTrans
        (sum_congr q D mulA mulB))
    · let Δ := (p ≐ i) :: lt p (succ i) :: Γ
      have atPivot : Δ ⊢[PRAAx] p ≐ i := Prf.hyp0
      have old := hPrefix.andE₁.wk.wk.impE (le_congr atPivot (.eqRefl p) (le_refl p))
      have next := hFactor.andE₁.wk.wk.impE atPivot.eqSymm
      have mulS := hs.wk.wk.eqTrans (product_congr q T D (.eqRefl S) next)
      have mulA := (product_congr q T D old.andE₁ (.eqRefl g)).eqTrans ha.wk.wk.eqSymm
      have mulB := (product_congr q T D old.andE₂ (.eqRefl h)).eqTrans hb.wk.wk.eqSymm
      exact mulS.eqTrans ((product_vector_add_right q T D S g h hq.wk.wk).eqTrans
        (sum_congr q D mulA mulB))

/-- If the three actual factor programs agree except at a live index
where the first factor is the residue sum of the other two, the first
fold is the residue sum of the other two complete folds. -/
theorem product_fold_one_factor_add (f g h : PTm 2) (q T D U N p x y z : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] lt p N)
    (hFactors : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (((var 0 ≐ Syn.shift p) ⟶ inst2 f (var 0) (Syn.shift x) ≐
        sumVector (Syn.shift q) (Syn.shift D) (inst2 g (var 0) (Syn.shift y))
          (inst2 h (var 0) (Syn.shift z))) ⋏
      (neg (var 0 ≐ Syn.shift p) ⟶
        (inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y)) ⋏
          (inst2 f (var 0) (Syn.shift x) ≐ inst2 h (var 0) (Syn.shift z)))))) :
    Γ ⊢[PRAAx] productFold f q T D U N x ≐
      sumVector q D (productFold g q T D U N y) (productFold h q T D U N z) := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let p' := Syn.shift p
  let x' := Syn.shift x
  let y' := Syn.shift y
  let z' := Syn.shift z
  let i : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := prefixSplit q' D' p' i (productFold f q' T' D' U' i x')
    (productFold g q' T' D' U' i y') (productFold h q' T' D' U' i z')
  have atN : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (by exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩) ?_ ?_
    · have base : Γ ⊢[PRAAx] prefixSplit q D p zero (productFold f q T D U zero x)
        (productFold g q T D U zero y) (productFold h q T D U zero z) := by
        refine .andI (.impI ?_) (.impI ?_)
        · have atZero := product_fold_zero (Γ := le zero p :: Γ) f q T D U x
          exact .andI (atZero.eqTrans (product_fold_zero g q T D U y).eqSymm)
            (atZero.eqTrans (product_fold_zero h q T D U z).eqSymm)
        · exact lt_irrefl p _ (lt_of_lt_of_le Prf.hyp0 (zero_le p))
      simpa only [I, i, q', T', D', U', p', x', y', z', subst_prefixSplit, subst_productFold,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
      have hq' : Δ ⊢[PRAAx] le one q' := by
        simpa [Δ, i, q', Fm.shift, Syn.shift] using hq.shift.wk.wk
      have hAll := hFactors.allOpen.wk.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N))
      have step := split_step q' T' D' p' i _ _ _ _ _ _ _ _ _ hq'
        (Prf.hyp0.wk : Δ ⊢[PRAAx] I) hAll
        (product_fold_succ f q' T' D' U' i x') (product_fold_succ g q' T' D' U' i y')
        (product_fold_succ h q' T' D' U' i z')
      simpa only [Δ, I, i, q', T', D', U', p', x', y', z', subst_prefixSplit, subst_productFold,
        subst_repl_shift, Syn.subst_var, Syn.repl_zero] using step
  have endSplit : Γ ⊢[PRAAx] prefixSplit q D p N (productFold f q T D U N x)
      (productFold g q T D U N y) (productFold h q T D U N z) := by
    simpa only [I, i, q', T', D', U', p', x', y', z', subst_prefixSplit, subst_productFold,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atN
  exact endSplit.andE₂.impE hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueFoldLinearity

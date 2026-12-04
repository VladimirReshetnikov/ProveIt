import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResiduePrimeDefect
import IPRADerivations.Core.Pigeonhole

/-!
# Invert a normalized element by finite multiplication

The map acts on all words in the prime residue basis. It multiplies
with the actual packet tensor and then takes each coordinate modulo
the prime. Injectivity gives a computed preimage of the packed unit.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimeInverse

open_ipra exports
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalJetResidueProducts (equalResidues)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def boundedRange (f : PTm 2) (K x : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift K) ⟶ lt (inst2 f (var 0) (Syn.shift x)) (Syn.shift K))

private def boundedInjective (f : PTm 2) (K x : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift K) ⟶ .all (lt (var 0) (Syn.shift (Syn.shift K)) ⟶
    (inst2 f (var 1) (Syn.shift (Syn.shift x)) ≐ inst2 f (var 0) (Syn.shift (Syn.shift x))) ⟶ (var 1 ≐ var 0)))

private def extensionData (K x y : PTm k) : PTm k := pairT K (pairT x y)
ipra_subst extensionData [subst_pairT]

private def extension (f : PTm 2) : PTm 2 :=
  let z := var 1
  let i := var 0
  sel (leBit (fstT z) i) (sndT (sndT z)) (inst2 f i (fstT (sndT z)))

private theorem extension_at (f : PTm 2) (K x y i : PTm k) :
    Γ ⊢[PRAAx] inst2 (extension f) i (extensionData K x y) ≐ sel (leBit K i) y (inst2 f i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, extensionData K x y] (extension f) ≐ _
  simp only [extension, extensionData, sel, leBit, one, PTm.subst_monus, PTm.subst_add, PTm.subst_mul, subst_inst2,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have rest := snd_pair (Γ := Γ) K (pairT x y)
  ipra_congr (sel (leBit (var 0) (var 3)) (var 1) (inst2 f (var 3) (var 2)) : PTm 4)
    with [fst_pair K (pairT x y), rest.sndE, rest.fstE, .eqRefl i]

private theorem extend_inside (f : PTm 2) (K x y i : PTm k) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] inst2 (extension f) i (extensionData K x y) ≐ inst2 f i x :=
  (extension_at f K x y i).eqTrans (sel_zero (leBit_of_lt hi))

private theorem extend_outside (f : PTm 2) (K x y i : PTm k) (hi : Γ ⊢[PRAAx] le K i) :
    Γ ⊢[PRAAx] inst2 (extension f) i (extensionData K x y) ≐ y :=
  (extension_at f K x y i).eqTrans (sel_one (leBit_of_le hi))

private def preimageWord (f : PTm 2) (K x y : PTm k) : PTm k :=
  Pigeonhole.phpI (extension f) K (extensionData K x y)

private theorem preimage_word_correct (f : PTm 2) (K x y : PTm k)
    (hy : Γ ⊢[PRAAx] lt y K) (ranges : Γ ⊢[PRAAx] boundedRange f K x)
    (injective : Γ ⊢[PRAAx] boundedInjective f K x) :
    let r := preimageWord f K x y
    Γ ⊢[PRAAx] lt r K ⋏ (inst2 f r x ≐ y) := by
  intro r
  let z := extensionData K x y
  let j := Pigeonhole.phpJ (extension f) K z
  have allRange : Γ ⊢[PRAAx] Permutation.rangeAll (extension f) K z := by
    refine .allI ?_
    let i : PTm (k+1) := var 0
    let K' := Syn.shift K
    let x' := Syn.shift x
    let y' := Syn.shift y
    let Δ := Γ.map Fm.shift
    have h : Δ ⊢[PRAAx] lt (inst2 (extension f) i (extensionData K' x' y')) K' := by
      refine .orE (lt_or_le i K') ?_ ?_
      · let inside := lt i K' :: Δ
        have bound : inside ⊢[PRAAx] lt i K' := Prf.hyp0
        have old : inside ⊢[PRAAx] lt (inst2 f i x') K' := ranges.allOpen.wk.impE bound
        exact lt_congr (extend_inside f K' x' y' i bound).eqSymm (.eqRefl K') old
      · let outside := le K' i :: Δ
        have bound : outside ⊢[PRAAx] le K' i := Prf.hyp0
        exact lt_congr (extend_outside f K' x' y' i bound).eqSymm (.eqRefl K') (Order.shift_lt hy).wk
    simpa only [Δ, K', x', y', i, z, Syn.shift, subst_extensionData] using h
  have collided := Pigeonhole.pigeonhole (S := extension f) allRange
  have rj : Γ ⊢[PRAAx] lt r j := collided.andE₁
  have rLive : Γ ⊢[PRAAx] lt r K := lt_of_lt_of_le rj collided.andE₂.andE₁
  have same : Γ ⊢[PRAAx] inst2 (extension f) r z ≐ inst2 (extension f) j z := collided.andE₂.andE₂
  have injAt : Γ ⊢[PRAAx] lt r K ⟶ lt j K ⟶ (inst2 f r x ≐ inst2 f j x) ⟶ (r ≐ j) := by
    have first : Γ ⊢[PRAAx] lt r K ⟶ .all (lt (var 0) (Syn.shift K) ⟶
        (inst2 f (Syn.shift r) (Syn.shift x) ≐ inst2 f (var 0) (Syn.shift x)) ⟶ (Syn.shift r ≐ var 0)) := by
      ipra_simpa_inst [boundedInjective, Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_inst2,
        Syn.subst_up_shift, Syn.up_zero, Syn.up_one] using Prf.allE r injective
    have rest := first.impE rLive
    have final : Γ ⊢[PRAAx] lt j K ⟶ (inst2 f r x ≐ inst2 f j x) ⟶ (r ≐ j) := by
      ipra_simpa_inst [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2] using Prf.allE j rest
    exact .impI final.wk
  refine .andI rLive (.orE (lt_or_le j K) ?_ ?_)
  · let Δ := lt j K :: Γ
    have jLive : Δ ⊢[PRAAx] lt j K := Prf.hyp0
    have equal := (extend_inside f K x y r rLive.wk).eqSymm.eqTrans
      (same.wk.eqTrans (extend_inside f K x y j jLive))
    have hit := ((injAt.wk.impE rLive.wk).impE jLive).impE equal
    exact .botE _ (le_lt_absurd _ (le_congr (.eqRefl j) hit.eqSymm (le_refl j)) rj.wk)
  · let Δ := le K j :: Γ
    have past : Δ ⊢[PRAAx] le K j := Prf.hyp0
    exact (extend_inside f K x y r rLive.wk).eqSymm.eqTrans (same.wk.eqTrans (extend_outside f K x y j past))

/-- The coefficient word of the actual multiplication, reduced at the
prime in the original residue basis. -/
def primeWordAction (P C p A W : PTm k) : PTm k :=
  packResidueVector p (width P)
    (productVector (modulus P) (productTable P C) (width P) A (residueWordVector p (width P) W))

ipra_subst primeWordAction [subst_packResidueVector, subst_productVector, subst_productTable, modulus, width,
  subst_fstT, subst_sndT, residueWordVector, subst_digitRows]

private def primeActionData (P C p A : PTm k) : PTm k := pairVector 3 ![P,C,p,A]
ipra_subst primeActionData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 4) : PTm k := pairVectorField 3 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 4) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 3 x i

private theorem field_at (P C p A : PTm k) (i : Fin 4) :
    Γ ⊢[PRAAx] field (primeActionData P C p A) i ≐ ![P,C,p,A] i :=
  pairVectorField_eq 3 ![P,C,p,A] (.eqRefl _) i

private def primeActionBody : PTm 2 :=
  let x := var 1
  primeWordAction (field x 0) (field x 1) (field x 2) (field x 3) (var 0)

private theorem prime_action_at (P C p A W : PTm k) :
    Γ ⊢[PRAAx] inst2 primeActionBody W (primeActionData P C p A) ≐ primeWordAction P C p A W := by
  simp only [primeActionBody, inst2, subst_primeWordAction, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (primeWordAction (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [field_at P C p A 0, field_at P C p A 1, field_at P C p A 2, field_at P C p A 3, .eqRefl W]

/-- Multiplication by the candidate row is injective on the finite
words of the residue prime. -/
def primeActionInjective (P C p A : PTm k) : Fm PTm k :=
  boundedInjective primeActionBody (pw p (width P)) (primeActionData P C p A)

/-- Supply the bounded injectivity guard by a cancellation law
stated directly for the actual prime action. -/
theorem prime_action_injective_intro (P C p A : PTm k)
    (law : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (pw p (width P))) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift (pw p (width P)))) ⟶
        (primeWordAction (Syn.shift (Syn.shift P)) (Syn.shift (Syn.shift C))
          (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift A)) (var 1) ≐
         primeWordAction (Syn.shift (Syn.shift P)) (Syn.shift (Syn.shift C))
          (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift A)) (var 0)) ⟶ (var 1 ≐ var 0)))) :
    Γ ⊢[PRAAx] primeActionInjective P C p A := by
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let K := pw p (width P)
  let x := primeActionData P C p A
  let P'' := Syn.shift (Syn.shift P)
  let C'' := Syn.shift (Syn.shift C)
  let p'' := Syn.shift (Syn.shift p)
  let A'' := Syn.shift (Syn.shift A)
  let i : PTm (k+2) := var 1
  let j : PTm (k+2) := var 0
  let Δ₁ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
  let Δ₂ := lt j (Syn.shift (Syn.shift K)) :: Δ₁.map Fm.shift
  let hit := inst2 primeActionBody i (Syn.shift (Syn.shift x)) ≐ inst2 primeActionBody j (Syn.shift (Syn.shift x))
  let Δ := hit :: Δ₂
  have rule := (law.allOpen.wk.impE (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt (var 0) (Syn.shift K))).allOpen.wk.impE
    (Prf.hyp0 : Δ₂ ⊢[PRAAx] lt j (Syn.shift (Syn.shift K)))
  have left : Δ ⊢[PRAAx] inst2 primeActionBody i (Syn.shift (Syn.shift x)) ≐ primeWordAction P'' C'' p'' A'' i := by
    simpa only [x, P'', C'', p'', A'', Syn.shift, subst_primeActionData] using prime_action_at (Γ := Δ) P'' C'' p'' A'' i
  have right : Δ ⊢[PRAAx] inst2 primeActionBody j (Syn.shift (Syn.shift x)) ≐ primeWordAction P'' C'' p'' A'' j := by
    simpa only [x, P'', C'', p'', A'', Syn.shift, subst_primeActionData] using prime_action_at (Γ := Δ) P'' C'' p'' A'' j
  have same : Δ ⊢[PRAAx] hit := Prf.hyp0
  exact rule.wk.impE (left.eqSymm.eqTrans (same.eqTrans right))

/-- The preimage of the actual packet unit under the prime word action. -/
def primeInverseWord (P C p A : PTm k) : PTm k :=
  preimageWord primeActionBody (pw p (width P)) (primeActionData P C p A)
    (packResidueVector p (width P) (unitVector P))

/-- An injective prime multiplication map produces a bounded word
whose product reduces to the actual packet unit at the prime. -/
theorem prime_inverse_word_correct (P C p A : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (inj : Γ ⊢[PRAAx] primeActionInjective P C p A) :
    let D := width P
    let W := primeInverseWord P C p A
    Γ ⊢[PRAAx] lt W (pw p D) ⋏
      (primeWordAction P C p A W ≐ packResidueVector p D (unitVector P)) := by
  intro D W
  let K := pw p D
  let x := primeActionData P C p A
  let y := packResidueVector p D (unitVector P)
  have bound : Γ ⊢[PRAAx] lt y K := pack_residue_vector_lt p D (unitVector P) hp
  have range : Γ ⊢[PRAAx] boundedRange primeActionBody K x := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
    let P' := Syn.shift P
    let C' := Syn.shift C
    let p' := Syn.shift p
    let A' := Syn.shift A
    let i : PTm (k+1) := var 0
    have fits : Δ ⊢[PRAAx] lt (primeWordAction P' C' p' A' i) (pw p' (width P')) :=
      pack_residue_vector_lt p' (width P') _ (Order.shift_one_le hp).wk
    simpa only [Δ, P', C', p', A', i, K, D, x, Syn.shift, subst_primeActionData, width,
      subst_fstT, subst_sndT, pw, subst_ap2] using
      lt_congr (prime_action_at P' C' p' A' i).eqSymm (.eqRefl _) fits
  have yes := preimage_word_correct primeActionBody K x y bound range inj
  exact .andI yes.andE₁ ((prime_action_at P C p A W).eqSymm.eqTrans yes.andE₂)

/-- The selected inverse word supplies the exact coordinate
agreement consumed by the prime-power lifting program. -/
theorem prime_inverse_word_agreement (P C p A : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (inj : Γ ⊢[PRAAx] primeActionInjective P C p A) :
    let D := width P
    let B := residueWordVector p D (primeInverseWord P C p A)
    Γ ⊢[PRAAx] equalResidues p D (productVector (modulus P) (productTable P C) D A B) (unitVector P) := by
  intro D B
  let M := productVector (modulus P) (productTable P C) D A B
  let U := unitVector P
  have words : Γ ⊢[PRAAx] packResidueVector p D M ≐ packResidueVector p D U :=
    (prime_inverse_word_correct P C p A hp inj).andE₂
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let p' := Syn.shift p
  let D' := Syn.shift D
  let M' := Syn.shift M
  let U' := Syn.shift U
  let l : PTm (k+1) := var 0
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have pos : Δ ⊢[PRAAx] le one p' := (Order.shift_one_le hp).wk
  have words' : Δ ⊢[PRAAx] packResidueVector p' D' M' ≐ packResidueVector p' D' U' := by
    simpa only [p', D', M', U', Fm.shift, Fm.subst_eq, Syn.shift, subst_packResidueVector] using words.shift.wk
  exact (pack_residue_vector_at p' D' M' l pos live).eqSymm.eqTrans
    ((digit_congr (.eqRefl p') words' (.eqRefl l)).eqTrans (pack_residue_vector_at p' D' U' l pos live))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimeInverse

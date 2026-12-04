import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterCyclicSeed

/-! Fixed-body exponent tables along the original subgroup scan.
The exponent update uses the membership table at the same stage. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentScan

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RetainedCyclicCharacter (exponent subst_exponent)
open RetainedCharacterCosetExtension (extendedExponent subst_extendedExponent)
open RetainedCharacterSubgroupScan (tableBody table_body_at table_value_live scan subst_scan)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def seedRows : PTm 2 :=
  exponent (fstT (var 1)) (sndT (var 1)) (var 0)

/-- Store the original cyclic exponents in the fixed-width readback format. -/
def seedExponents (q u : PTm n) : PTm n := sequence seedRows q (pairT q u)

ipra_subst seedExponents [subst_sequence,subst_pairT]

theorem seed_at (q u a : PTm n) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] inst2 tableBody a (seedExponents q u) ≐ exponent q u a := by
  let T := seedExponents q u
  have w : Γ ⊢[PRAAx] length T ≐ q := sequence_length _ _ _
  have row : Γ ⊢[PRAAx] inst2 seedRows a (pairT q u) ≐ exponent q u a := by
    simp only [seedRows,inst2,subst_exponent,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (exponent (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair q u,snd_pair q u,.eqRefl a] using [subst_exponent]
  rw [table_body_at]
  exact (table_value_live T a (lt_congr (.eqRefl _) w.eqSymm ha)).eqTrans
    ((sequence_decode seedRows ha).eqTrans row)

private def updateData (q u H E : PTm n) : PTm n := pairT (pairT q u) (pairT H E)

ipra_subst updateData [subst_pairT]

private def updateRows : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  extendedExponent tableBody tableBody (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

/-- The arithmetic extension is stored with the unchanged original width. -/
def nextExponents (q u H E : PTm n) : PTm n := sequence updateRows q (updateData q u H E)

ipra_subst nextExponents [subst_sequence,subst_updateData]

theorem next_exp_at (q u H E a : PTm n) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] inst2 tableBody a (nextExponents q u H E) ≐
      extendedExponent tableBody tableBody q u H E a := by
  let T := nextExponents q u H E
  let p := fstT (updateData q u H E)
  let r := sndT (updateData q u H E)
  have hp : Γ ⊢[PRAAx] p ≐ pairT q u := fst_pair _ _
  have hr : Γ ⊢[PRAAx] r ≐ pairT H E := snd_pair _ _
  have w : Γ ⊢[PRAAx] length T ≐ q := sequence_length _ _ _
  have row : Γ ⊢[PRAAx] inst2 updateRows a (updateData q u H E) ≐
      extendedExponent tableBody tableBody q u H E a := by
    simp only [updateRows,inst2,subst_extendedExponent,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (extendedExponent tableBody tableBody (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [(congrFst hp).eqTrans (fst_pair _ _),(congrSnd hp).eqTrans (snd_pair _ _),
        (congrFst hr).eqTrans (fst_pair _ _),(congrSnd hr).eqTrans (snd_pair _ _),.eqRefl a]
      using [subst_extendedExponent]
  rw [table_body_at]
  exact (table_value_live T a (lt_congr (.eqRefl _) w.eqSymm ha)).eqTrans
    ((sequence_decode updateRows ha).eqTrans row)

private def expData (q H E : PTm n) : PTm n := pairT q (pairT H E)

private def expStep : PTm 3 :=
  let q := fstT (var 2)
  let H := fstT (sndT (var 2))
  sel (eqb (gcd (var 0) q) one)
    (nextExponents q (var 0) (scan q H (var 0)) (var 1)) (var 1)

/-- The fixed-body exponent scan uses the same old membership table
and the same unit branch as the membership recursion. -/
def scanExponents (q H E k : PTm n) : PTm n :=
  ap2 (rec2 (sndT (sndT (var 0))) expStep) k (expData q H E)

ipra_subst scanExponents [expData,subst_ap2,subst_pairT]

theorem exp_scan_zero (q H E : PTm n) : Γ ⊢[PRAAx] scanExponents q H E zero ≐ E := by
  have read : Γ ⊢[PRAAx] scanExponents q H E zero ≐ sndT (sndT (expData q H E)) := by
    simpa only [scanExponents,subst_sndT,Syn.subst_var,Matrix.cons_val_zero] using
      rec2_zero (Γ := Γ) (sndT (sndT (var 0))) expStep (expData q H E)
  exact read.eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

theorem exp_scan_succ (q H E k : PTm n) :
    Γ ⊢[PRAAx] scanExponents q H E (succ k) ≐
      sel (eqb (gcd k q) one) (nextExponents q k (scan q H k) (scanExponents q H E k))
        (scanExponents q H E k) := by
  let x := expData q H E
  let q' := fstT x
  let H' := fstT (sndT x)
  let W := scanExponents q H E k
  have qr : Γ ⊢[PRAAx] q' ≐ q := fst_pair _ _
  have hr : Γ ⊢[PRAAx] H' ≐ H := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have read : Γ ⊢[PRAAx] scanExponents q H E (succ k) ≐
      sel (eqb (gcd k q') one) (nextExponents q' k (scan q' H' k) W) W := by
    simpa only [scanExponents,W,x,q',H',expStep,sel,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,
      subst_gcd',subst_eqb,subst_scan,subst_nextExponents,subst_fstT,subst_sndT,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
      using rec2_succ (Γ := Γ) (sndT (sndT (var 0))) expStep k x
  have flag := Common.congrEqb (congrGcd (.eqRefl k) qr) (.eqRefl one)
  have hd : Γ ⊢[PRAAx] scan q' H' k ≐ scan q H k := by
    ipra_congr (scan (var 0) (var 1) (var 2) : PTm 3) with [qr,hr,.eqRefl k] using [subst_scan]
  have done : Γ ⊢[PRAAx] nextExponents q' k (scan q' H' k) W ≐ nextExponents q k (scan q H k) W := by
    ipra_congr (nextExponents (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [qr,.eqRefl k,hd,.eqRefl W] using [subst_nextExponents]
  exact read.eqTrans (congrAdd (congrMul flag done) (congrMul (congrMonus (.eqRefl _) flag) (.eqRefl W)))

theorem exp_scan_succ_unit_row (q H E k a : PTm n)
    (hu : Γ ⊢[PRAAx] gcd k q ≐ one) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] inst2 tableBody a (scanExponents q H E (succ k)) ≐
      extendedExponent tableBody tableBody q k (scan q H k) (scanExponents q H E k) a :=
  (congrInst2 tableBody (.eqRefl a) ((exp_scan_succ q H E k).eqTrans (sel_one (eqb_of_eq hu)))).eqTrans
    (next_exp_at q k (scan q H k) (scanExponents q H E k) a ha)

theorem exp_scan_succ_nonunit (q H E k : PTm n) (hu : Γ ⊢[PRAAx] neg (gcd k q ≐ one)) :
    Γ ⊢[PRAAx] scanExponents q H E (succ k) ≐ scanExponents q H E k :=
  (exp_scan_succ q H E k).eqTrans (sel_zero (eqb_of_ne hu))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentScan

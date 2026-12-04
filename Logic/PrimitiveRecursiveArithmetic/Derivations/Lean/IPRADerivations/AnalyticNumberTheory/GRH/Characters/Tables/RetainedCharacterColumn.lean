import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterCycle
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-! Exact identity and nonunit columns of the original generated character family. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterColumn

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelCharacterSamples (sample subst_sample)
open GeneratedExponentTables (count block subst_count)
open GaussianRationalFiniteSum (sum termsEqual)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open StandardGaussianFiniteFolds (naturalPoint)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalRiemannRefinement (constantBody constant_entry constant_sum natural_scale_succ)
open GaussianRationalSyntheticDivision (qone qzero_add qzero_canonical qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open NonprincipalExponentCoefficient (valueRow subst_valueRow subst_naturalPoint)
open RetainedCharacterCycle (packet_support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_at_identity_residue (q o c N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] rem N q ≐ rem one q) :
    Γ ⊢[PRAAx] sample q o c N ≐ qone := by
  let T := entry (block q) o
  have e : Γ ⊢[PRAAx] valueRow (sndT T) (fstT T) c (rem N q) ≐ valueRow (sndT T) (fstT T) c (rem one q) := by
    ipra_congr (valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl (sndT T),.eqRefl (fstT T),.eqRefl c,hr] using [subst_valueRow]
  exact e.eqTrans (ChangedLevelPrimeIdentity.character_sample_one q o c hq ho)

theorem sample_at_nonunit (q o c N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hu : Γ ⊢[PRAAx] neg (gcd N q ≐ one)) :
    Γ ⊢[PRAAx] sample q o c N ≐ qzero := by
  let T := entry (block q) o
  let r := rem N q
  let d := entry (sndT T) r
  have B : Γ ⊢[PRAAx] RawCharacterVerifier.nonzeroT d ≐ zero :=
    (packet_support q o r ho (rem_lt' hq N)).eqTrans
      ((Common.congrEqb (gcd_rem hq N) (.eqRefl one)).eqTrans (eqb_of_ne hu))
  have mask : Γ ⊢[PRAAx] naturalPoint (RawCharacterVerifier.nonzeroT d) ≐ qzero := by
    change Γ ⊢[PRAAx] naturalPoint _ ≐ naturalPoint zero
    ipra_congr (naturalPoint (var 0) : PTm 1) with [B] using [subst_naturalPoint]
  exact (qmul_congr mask (.eqRefl _)).eqTrans (qmul_zero_left _)

private def columnData (q c N : PTm n) : PTm n := pairT q (pairT c N)

private def columnBody : PTm 2 :=
  let x := var 1
  sample (fstT x) (var 0) (fstT (sndT x)) (sndT (sndT x))

private theorem column_body_at (q c N o : PTm n) :
    Γ ⊢[PRAAx] inst2 columnBody o (columnData q c N) ≐ sample q o c N := by
  let x := columnData q c N
  have qr : Γ ⊢[PRAAx] fstT x ≐ q := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT x ≐ pairT c N := snd_pair _ _
  simp only [inst2,columnBody,subst_sample,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] sample (fstT x) o (fstT (sndT x)) (sndT (sndT x)) ≐ sample q o c N
  ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [qr,.eqRefl o,(congrFst r).eqTrans (fst_pair _ _),(congrSnd r).eqTrans (snd_pair _ _)]
    using [subst_sample]

/-- The character sum includes the principal unit indicator once, in addition
to the actual retained nonprincipal slots. -/
def characterColumn (q c N : PTm n) : PTm n :=
  qadd (naturalPoint (eqb (gcd N q) one)) (sum columnBody (count q) (columnData q c N))

private theorem shift_count (q : PTm n) : Syn.shift (count q) = count (Syn.shift q) := by
  simp only [Syn.shift,subst_count]

private theorem shift_columnData (q c N : PTm n) :
    Syn.shift (columnData q c N) = columnData (Syn.shift q) (Syn.shift c) (Syn.shift N) := by
  simp only [Syn.shift,columnData,subst_pairT]

private theorem retained_column_constant (q c N v : PTm n)
    (h : lt (var 0) (count (Syn.shift q)) :: Γ.map Fm.shift ⊢[PRAAx]
      sample (Syn.shift q) (var 0) (Syn.shift c) (Syn.shift N) ≐ Syn.shift v) :
    Γ ⊢[PRAAx] sum columnBody (count q) (columnData q c N) ≐ natScale (count q) v := by
  have hrows : Γ ⊢[PRAAx] termsEqual columnBody constantBody (count q) (columnData q c N) v := by
    refine .allI (.impI ?_)
    rw [shift_count,shift_columnData,constant_entry]
    exact (column_body_at _ _ _ _).eqTrans h
  have tally : Γ ⊢[PRAAx] sum columnBody (count q) (columnData q c N) ≐ sum constantBody (count q) v :=
    GaussianRationalFiniteSum.sum_congr_bounded columnBody constantBody (count q) (columnData q c N) v hrows
  have scale : Γ ⊢[PRAAx] sum constantBody (count q) v ≐ natScale (count q) v :=
    constant_sum v (count q)
  exact tally.eqTrans scale

theorem character_column_at_identity (q c N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hr : Γ ⊢[PRAAx] rem N q ≐ rem one q) :
    Γ ⊢[PRAAx] characterColumn q c N ≐ natScale (succ (count q)) qone := by
  have red : Γ ⊢[PRAAx] gcd (rem N q) q ≐ gcd (rem one q) q := by
    have e := Prf.eqCongr (Γ := Γ) (gcd (var 0) (var 1) : PTm 2)
      (σ := ![rem N q,q]) (σ' := ![rem one q,q]) (fun i => by
        fin_cases i
        · exact hr
        · exact .eqRefl q)
    simpa only [subst_ex2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      ConciseIPRA.PTm.subst_succ] using e
  have eq : Γ ⊢[PRAAx] gcd N q ≐ one :=
    (gcd_rem hq N).eqSymm.eqTrans (red.eqTrans ((gcd_rem hq one).eqTrans (gcd_one_left q)))
  have principal : Γ ⊢[PRAAx] naturalPoint (eqb (gcd N q) one) ≐ qone := by
    change Γ ⊢[PRAAx] naturalPoint _ ≐ naturalPoint one
    ipra_congr (naturalPoint (var 0) : PTm 1) with [eqb_of_eq eq] using [subst_naturalPoint]
  have retained := retained_column_constant (Γ := Γ) q c N qone (by
    have hqs := Common.pos_shift hq
    have hrs : Γ.map Fm.shift ⊢[PRAAx] rem (Syn.shift N) (Syn.shift q) ≐ rem one (Syn.shift q) := by
      simpa only [Syn.shift,rem,subst_ap2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using Order.shift_eq hr
    simpa only [Syn.shift,GaussianRationalSyntheticDivision.subst_qone] using
      sample_at_identity_residue (Syn.shift q) (var 0) (Syn.shift c) (Syn.shift N) hqs.wk Prf.hyp0 hrs.wk)
  exact (qadd_congr principal retained).eqTrans ((qadd_commutative _ _).eqTrans
    (natural_scale_succ (count q) qone).eqSymm)

theorem character_column_at_nonunit (q c N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] neg (gcd N q ≐ one)) :
    Γ ⊢[PRAAx] characterColumn q c N ≐ qzero := by
  have principal : Γ ⊢[PRAAx] naturalPoint (eqb (gcd N q) one) ≐ qzero := by
    change Γ ⊢[PRAAx] naturalPoint _ ≐ naturalPoint zero
    ipra_congr (naturalPoint (var 0) : PTm 1) with [eqb_of_ne hu] using [subst_naturalPoint]
  have retained := retained_column_constant (Γ := Γ) q c N qzero (by
    have hqs := Common.pos_shift hq
    have hus : Γ.map Fm.shift ⊢[PRAAx] neg (gcd (Syn.shift N) (Syn.shift q) ≐ one) := by
      simpa only [Fm.shift,Syn.shift,subst_neg,Fm.subst_eq,subst_gcd',
        ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hu.shift
    simpa only [Syn.shift,GaussianRationalHorner.subst_qzero] using
      sample_at_nonunit (Syn.shift q) (var 0) (Syn.shift c) (Syn.shift N) hqs.wk Prf.hyp0 hus.wk)
  have zeroScale : Γ ⊢[PRAAx] natScale (count q) qzero ≐ qzero :=
    (natScale_as_product _ _).eqTrans (qmul_zero_right _)
  exact (qadd_congr principal (retained.eqTrans zeroScale)).eqTrans (qzero_add _ qzero_canonical)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterColumn

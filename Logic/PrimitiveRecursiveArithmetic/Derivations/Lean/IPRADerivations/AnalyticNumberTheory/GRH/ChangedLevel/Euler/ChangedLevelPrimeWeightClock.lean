import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeFactor
import IPRADerivations.Core.SumLemmas

/-!
# A shared weight clock for the finite prime correction

The individual product clocks are primitive-recursive natural terms
independent of the raw weight clock. Their finite sum pays all of them
and preserves a supplied baseline precision.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeWeightClock

open_ipra
open ChangedLevelPrimeFactor (rowClock subst_rowClock clocks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def clockData (p d a b tpos tneg den : PTm n) : PTm n :=
  pairT (pairT p d) (pairT (pairT a b) (pairT tpos (pairT tneg den)))

private def clockBody : PTm 2 :=
  let v := var 1
  let pd := fstT v
  let ab := fstT (sndT v)
  let ts := sndT (sndT v)
  rowClock (fstT pd) (sndT pd) (succ (var 0)) (fstT ab) (sndT ab) (fstT ts)
    (fstT (sndT ts)) (sndT (sndT ts))

ipra_subst clockData

def weightClockFor (L p d a b tpos tneg den Kmin : PTm n) : PTm n :=
  Kmin+ap2 (sumF clockBody) L (clockData p d a b tpos tneg den)

ipra_subst weightClockFor

private theorem clock_body_at (i p d a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] inst2 clockBody i (clockData p d a b tpos tneg den) ≐ rowClock p d (succ i) a b tpos tneg den := by
  let T := pairT tpos (pairT tneg den)
  let S := pairT (pairT a b) T
  have pd : Γ ⊢[PRAAx] fstT (clockData p d a b tpos tneg den) ≐ pairT p d := fst_pair _ _
  have tails : Γ ⊢[PRAAx] sndT (clockData p d a b tpos tneg den) ≐ S := snd_pair _ _
  have ab := (congrFst tails).eqTrans (fst_pair (pairT a b) T)
  have ts := (congrSnd tails).eqTrans (snd_pair (pairT a b) T)
  have tn := (congrSnd ts).eqTrans (snd_pair tpos (pairT tneg den))
  simp only [inst2,clockBody,subst_rowClock,subst_fstT,subst_sndT,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (rowClock (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8) with
    [(congrFst pd).eqTrans (fst_pair p d), (congrSnd pd).eqTrans (snd_pair p d), .eqRefl (succ i),
     (congrFst ab).eqTrans (fst_pair a b), (congrSnd ab).eqTrans (snd_pair a b),
     (congrFst ts).eqTrans (fst_pair tpos (pairT tneg den)),
     (congrFst tn).eqTrans (fst_pair tneg den), (congrSnd tn).eqTrans (snd_pair tneg den)]

theorem reserve_pays_baseline (L p d a b tpos tneg den Kmin : PTm n) :
    Γ ⊢[PRAAx] le Kmin (weightClockFor L p d a b tpos tneg den Kmin) :=
  le_add_right _ _

theorem reserve_pays_row (L p d a b tpos tneg den Kmin i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] le (rowClock p d (succ i) a b tpos tneg den) (weightClockFor L p d a b tpos tneg den Kmin) := by
  let X := clockData p d a b tpos tneg den
  have h := term_le_sum clockBody (x := X) hi
  exact le_trans (le_congr (clock_body_at i p d a b tpos tneg den) (.eqRefl _) h)
    (le_add_left (ap2 (sumF clockBody) L X) Kmin)

/-- One explicit natural term satisfies the whole row-clock premise of
the original finite Euler comparison, for every row through the cutoff. -/
theorem reserve_pays_clocks (L p d a b tpos tneg den Kmin : PTm n) :
    Γ ⊢[PRAAx] clocks L d (weightClockFor L p d a b tpos tneg den Kmin) p a b tpos tneg den := by
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh L) :: Γ.map Fm.shift
  simpa only [Δ,sh,i,Syn.shift,subst_weightClockFor] using
    reserve_pays_row (sh L) (sh p) (sh d) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh Kmin) i
      (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh L))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeWeightClock

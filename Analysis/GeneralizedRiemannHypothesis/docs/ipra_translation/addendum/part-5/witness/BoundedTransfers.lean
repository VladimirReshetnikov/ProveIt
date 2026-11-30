import DiskBridge
import BoolElim

/-! Concrete first-order search terms at both open endpoint implications.
The external analytic inputs are bounded-existence implications in the object calculus. -/
namespace GRHPort.BoundedTransfers
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open GRHPort.Scan GRHPort.BoolElim DiskPort
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {n : Nat} {Γ : List (Fm PTm n)}

abbrev powTerm (a b : PTm n) := app powR (pair a b)
abbrev diskClock (d t : PTm n) :=
  powTerm (num 2) (powTerm (num 2048 + d + t) (num 12))
abbrev arithClock (v : PTm n) :=
  powTerm (num 2) (powTerm (num 2) (powTerm (num 1024 + v) (num 6)))

abbrev exTerm (d t : PTm n) :=
  app RiemannIPRA.excess (Fin.cases d (Fin.cases zero (Fin.cases zero (Fin.cases (succ zero) (fun _ => t)))))
abbrev exRow : PR 2 :=
  .comp RiemannIPRA.excess (Fin.cases (.proj 1) (Fin.cases zeroR (Fin.cases zeroR
    (Fin.cases (numeral 1) (fun _ => .proj 0)))))

abbrev degree (v : PTm n) :=
  monus (app d_word.code (pair v zero)) (num 1)
abbrev diskWitness (d t : PTm n) := lastAt d_bad_disk.code (diskClock d t) emp
abbrev cutWitness (v : PTm n) :=
  lastAt exRow (arithClock v) (fun _ => degree v)
abbrev isFoundDisk (d t : PTm n) : Fm PTm n :=
  at' (anyP d_bad_disk.code) (diskClock d t) emp ≐ num 1
abbrev isFoundPacket (v : PTm n) : Fm PTm n :=
  at' (anyP exRow) (arithClock v) (fun _ => degree v) ≐ num 1

private theorem exRead (d t : PTm n) :
    Prf PRAAx Γ (at' exRow t (fun _ => d) ≐ exTerm d t) := by
  refine (PRA.comp _ _ _).eqTrans (congrApp _ ?_)
  refine Fin.cases (PRA.proj 1 _) (fun i => ?_)
  refine Fin.cases (zeroK_eq _) (fun i => ?_) i
  refine Fin.cases (zeroK_eq _) (fun i => ?_) i
  refine Fin.cases (numRead 1 _) (fun i => ?_) i
  exact PRA.proj 0 _

private theorem unaryRead (t : PTm n) :
   at' d_bad_disk.code t emp = app d_bad_disk.code (fun _ => t) := by
  change app _ _ = app _ _
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem incompatible {a : PTm n}
    (hit : Prf PRAAx Γ (app clipR (fun _ => a) ≐ num 1))
    (z : Prf PRAAx Γ (a ≐ zero)) : Prf PRAAx Γ Fm.bot := by
  exact succ_ne_zero' Fm.bot (hit.eqSymm.eqTrans ((congrApp clipR (fun _ => z)).eqTrans clipZero))

theorem diskHit (d t : PTm n) (yes : Prf PRAAx Γ (isFoundDisk d t)) :
    Prf PRAAx Γ (neg (diskAt (diskWitness d t))) := by
  apply Prf.impI
  have hit := (anyAcceptedRow d_bad_disk.code (diskClock d t) emp yes).andE₂
  rw [unaryRead] at hit
  exact incompatible hit.wk Prf.hyp0

theorem packetHit (v : PTm n) (yes : Prf PRAAx Γ (isFoundPacket v)) :
    Prf PRAAx Γ (neg (packetAt (degree v) (cutWitness v))) := by
  apply Prf.impI
  have hit := (anyAcceptedRow exRow (arithClock v) (fun _ => degree v) yes).andE₂
  apply incompatible hit.wk
  exact (exRead (degree v) (cutWitness v)).eqTrans Prf.hyp0

variable {k : Nat}

private theorem anyNext (f : PR (k+1)) (i : PTm n) (u : Env k n) : Prf PRAAx Γ
    (at' (anyP f) (succ i) u ≐ app clipR (fun _ => at' (anyP f) i u + at' f i u)) := by
  refine (PRA.precSucc _ _ i u).eqTrans <| (PRA.comp clipR _ _).eqTrans <| congrApp clipR ?_
  intro j
  exact (PRA.comp addR _ _).eqTrans ((addRead _).eqTrans (congrAdd (PRA.proj 1 _) (stepRead _ _ _ _)))

private theorem changeIndex (f : PR (k+1)) (u : Env k n) {i j : PTm n} (eq : Prf PRAAx Γ (i ≐ j)) :
    Prf PRAAx Γ (at' f i u ≐ at' f j u) := congrApp _ (fun t => Fin.cases eq (fun _ => .eqRefl _) t)
private theorem subAt {l : Nat} (σ : Env n l) (f : PR (k+1)) (i : PTm n) (u : Env k n) :
    Syn.subst σ (at' f i u) = at' f (Syn.subst σ i) (fun j => Syn.subst σ (u j)) := by
  change app _ _ = app _ _; congr 1; funext j; exact Fin.cases rfl (fun _ => rfl) j
private abbrev tailEnv : Env k (k+2) := fun j => Syn.var j.succ.succ
private abbrev posInv (f : PR (k+1)) : Fm PTm (k+2) :=
  le (succ (Syn.var 1)) (Syn.var 0) ⟶ (neg (at' f (Syn.var 1) tailEnv ≐ zero)) ⟶ (at' (anyP f) (Syn.var 0) tailEnv ≐ num 1)

/-- A raw nonzero row forces a positive bounded scan at every longer prefix.
This also applies to an excess larger than one. -/
theorem positiveRow (f : PR (k+1)) (j i : PTm n) (u : Env k n)
    (lt : Prf PRAAx Γ (le (succ j) i)) (row : Prf PRAAx Γ (neg (at' f j u ≐ zero))) :
    Prf PRAAx Γ (at' (anyP f) i u ≐ num 1) := by
  have all : Prf PRAAx [] (posInv f) := by
    apply LeanProofs.IPRA.ind (posInv f) (show (posInv f).QF from ⟨trivial,⟨trivial,trivial⟩,trivial⟩)
    · simp only [posInv,neg,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_num,PTm.subst_zero,subAt,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
      apply Prf.impI
      exact succ_ne_zero' _ ((monus_zero _).eqSymm.eqTrans Prf.hyp0)
    · simp only [posInv,neg,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_num,PTm.subst_zero,subAt,Syn.subst_var,Syn.repl_zero,repl_one]
      apply Prf.impI; apply Prf.impI
      let j : PTm (k+2) := Syn.var 1
      let t : PTm (k+2) := Syn.var 0
      let S := le (succ j) (succ t)
      let W := neg (at' f j tailEnv ≐ zero)
      let Δ := W :: S :: [posInv f]
      have cmp : Prf PRAAx Δ (le j t) := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp1
      have hit : Prf PRAAx Δ W := Prf.hyp0
      have ih : Prf PRAAx Δ (posInv f) := (show Prf PRAAx [posInv f] (posInv f) from Prf.hyp0).wk.wk
      apply Prf.eqTrans (anyNext _ _ _)
      refine .orE (lt_or_eq_of_le cmp) ?_ ?_
      · have prev := Prf.impE (.impE ih.wk (show Prf PRAAx ((LeanProofs.IPRA.lt j t)::Δ) (le (succ j) t) from Prf.hyp0)) hit.wk
        exact (congrApp clipR (fun _ => (congrAdd prev (.eqRefl _)).eqTrans ((succ_add _ _).eqTrans (congrSucc (zero_add _))))).eqTrans (clipS _)
      · let a := at' f t tailEnv
        let Θ := (j ≐ t)::Δ
        have reindex : Prf PRAAx Θ (a ≐ at' f j tailEnv) :=
          changeIndex f tailEnv (show Prf PRAAx Θ (t ≐ j) from Prf.hyp0.eqSymm)
        refine Prf.orE (zero_or_succ a) ?_ ?_
        · exact Prf.botE _ (Prf.impE hit.wk.wk (reindex.eqSymm.wk.eqTrans Prf.hyp0))
        · have ss : Prf PRAAx ((a ≐ succ (LeanProofs.IPRA.PTm.pred a))::Θ)
              (a ≐ succ (LeanProofs.IPRA.PTm.pred a)) := Prf.hyp0
          exact (congrApp clipR (fun _ => (congrAdd (.eqRefl _) ss).eqTrans (add_succ _ _))).eqTrans (clipS _)
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (push i (push j u))
  simp only [posInv,neg,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_num,PTm.subst_zero,subAt,Syn.subst_var] at out
  exact .impE (.impE out lt) row

theorem diskFoundAt (d t j : PTm n) (range : Prf PRAAx Γ (le (succ j) (diskClock d t)))
    (accepted : Prf PRAAx Γ (neg (diskAt j))) : Prf PRAAx Γ (isFoundDisk d t) := by
  apply positiveRow d_bad_disk.code j
  · exact range
  · rw [unaryRead]
    exact accepted

theorem packetFoundAt (v j : PTm n) (range : Prf PRAAx Γ (le (succ j) (arithClock v)))
    (failed : Prf PRAAx Γ (neg (packetAt (degree v) j))) : Prf PRAAx Γ (isFoundPacket v) := by
  apply positiveRow exRow j
  · exact range
  · apply Prf.impI
    exact Prf.impE failed.wk ((exRead (degree v) j).eqSymm.eqTrans Prf.hyp0)

/-- On a failed packet, a bounded disk hit is sufficient as an object premise. -/
theorem forward (coverage : Prf (n := 2) PRAAx []
    ((neg (packetAt (PTm.var 1) (PTm.var 0))) ⟶ isFoundDisk (PTm.var 1) (PTm.var 0))) :
    Prf PRAAx [] (noBadDisk ⟶ RiemannIPRA.GRH) := by
  apply noDisk_to_packet (diskWitness (PTm.var 1) (PTm.var 0))
  apply Prf.impI
  refine Prf.orE (eq_or_ne (exTerm (PTm.var 1) (PTm.var 0)) zero) Prf.hyp0 ?_
  exact Prf.botE _ (Prf.impE (diskHit _ _ (Prf.impE coverage.ofNil Prf.hyp0)) Prf.hyp0.wk)

/-- On a successful disk, a bounded hit of the original excess suffices. -/
theorem reverse (coverage : Prf (n := 1) PRAAx []
    ((neg (diskAt (PTm.var 0))) ⟶ isFoundPacket (PTm.var 0))) :
    Prf PRAAx [] (RiemannIPRA.GRH ⟶ noBadDisk) := by
  apply packet_to_noDisk (degree (PTm.var 0)) (cutWitness (PTm.var 0))
  apply Prf.impI
  refine Prf.orE (eq_or_ne (app d_bad_disk.code (fun _ => PTm.var 0)) zero) Prf.hyp0 ?_
  exact Prf.botE _ (Prf.impE (packetHit _ (Prf.impE coverage.ofNil Prf.hyp0)) Prf.hyp0.wk)

#print axioms positiveRow
#print axioms diskFoundAt
#print axioms packetFoundAt
#print axioms diskHit
#print axioms packetHit
#print axioms forward
#print axioms reverse
end GRHPort.BoundedTransfers

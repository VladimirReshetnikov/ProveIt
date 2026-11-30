import DiskProgram
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open scoped Fm
namespace DiskPort

def diskAt (x : PTm n) : Fm PTm n :=
  .eq (.app d_bad_disk.code (fun _ => x)) PTm.zero
def packetAt (d t : PTm n) : Fm PTm n :=
  RHHierarchy.atom RiemannIPRA.excess d PTm.zero PTm.zero (PTm.succ PTm.zero) t
def diskAll (n : Nat) : Fm PTm n := .all (diskAt (.var 0))
def packetAll (n : Nat) : Fm PTm n := .all (.all (packetAt (.var 1) (.var 0)))

private theorem diskAt_sub {k n} (x : PTm k) (s : Fin k → PTm n) :
    (diskAt x).subst s = diskAt (Syn.subst s x) := by
  simp [diskAt]

private theorem packetAt_sub {k n} (x y : PTm k) (s : Fin k → PTm n) :
    (packetAt x y).subst s = packetAt (Syn.subst s x) (Syn.subst s y) := by
  simp [packetAt,RHHierarchy.atom]
  congr 2
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [Fin.cases_succ]
  refine Fin.cases (PTm.subst_zero s) (fun j => ?_) j
  simp only [Fin.cases_succ]
  refine Fin.cases (PTm.subst_zero s) (fun j => ?_) j
  simp only [Fin.cases_succ]
  refine Fin.cases (by simp) (fun _ => rfl) j


private theorem useDisk (x : PTm n) (h : Prf PRAAx Γ (diskAll n)) :
    Prf PRAAx Γ (diskAt x) := by
  have hh := Prf.allE x h
  simpa [diskAt_sub,Syn.inst] using hh

private theorem usePacket (d t : PTm n) (h : Prf PRAAx Γ (packetAll n)) :
    Prf PRAAx Γ (packetAt d t) := by
  have hh := Prf.allE d h
  have ht := Prf.allE t hh
  simpa [Fm.subst,packetAt_sub,Syn.up] using ht

/-- The empty-context premises are the finite analytic transfer sequents.
    The result is an implication *in* the object logic. -/
theorem noDisk_to_packet (w : PTm 2)
    (bridge : Prf PRAAx [] ((diskAt w) ⟶ (packetAt (PTm.var 1) (PTm.var 0)))) :
    Prf PRAAx [] (noBadDisk ⟶ RiemannIPRA.GRH) := by
  apply Prf.impI
  apply Prf.allI
  apply Prf.allI
  apply Prf.impE (bridge.ofNil)
  apply useDisk
  apply Prf.hyp
  change diskAll 2 ∈ [noBadDisk.shift.shift]
  have h : noBadDisk.shift.shift = diskAll 2 := by
    change (diskAll 0).shift.shift = diskAll 2
    simp [diskAll,Fm.shift,diskAt_sub,Syn.up]
  simp [h]

theorem packet_to_noDisk (d t : PTm 1)
    (bridge : Prf PRAAx [] ((packetAt d t) ⟶ (diskAt (PTm.var 0)))) :
    Prf PRAAx [] (RiemannIPRA.GRH ⟶ noBadDisk) := by
  apply Prf.impI
  apply Prf.allI
  apply Prf.impE (bridge.ofNil)
  apply usePacket
  apply Prf.hyp
  change packetAll 1 ∈ [RiemannIPRA.GRH.shift]
  have h : RiemannIPRA.GRH.shift = packetAll 1 := by
    change (packetAll 0).shift = packetAll 1
    simp [packetAll,Fm.shift,Fm.subst,packetAt_sub,Syn.up]
  simp [h]

#print axioms noDisk_to_packet
#print axioms packet_to_noDisk
end DiskPort

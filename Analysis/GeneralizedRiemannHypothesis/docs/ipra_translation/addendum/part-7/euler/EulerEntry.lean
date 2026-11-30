import IPRADerivations.Core.Tactic
import IPRADerivations.Core.Order

namespace GRHPort.EulerEntry
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open scoped Fm
open Syn
open LeanProofs.ConciseIPRA.PTm (zero succ)

inductive Expr where
  | var (i : Fin 4)
  | lit (a : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  | pow (a : Expr) (k : Nat)

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Pow Expr Nat := ⟨Expr.pow⟩
instance (k : Nat) : OfNat Expr k := ⟨Expr.lit k⟩

def ev {A : Type} [CommSemiring A] (v : Fin 4 → A) : Expr → A
  | .var i => v i
  | .lit a => (a : A)
  | .add a b => ev v a + ev v b
  | .mul a b => ev v a * ev v b
  | .pow a k => ev v a ^ k

private theorem evA {A : Type} [CommSemiring A] (v : Fin 4 → A) (a b : Expr) :
    ev v (a+b) = ev v a + ev v b := rfl
private theorem evM {A : Type} [CommSemiring A] (v : Fin 4 → A) (a b : Expr) :
    ev v (a*b) = ev v a * ev v b := rfl
private theorem evP {A : Type} [CommSemiring A] (v : Fin 4 → A) (a : Expr) (k : Nat) :
    ev v (a^k) = ev v a ^ k := rfl
private theorem evN {A : Type} [CommSemiring A] (v : Fin 4 → A) (k : Nat) :
    ev v (OfNat.ofNat k : Expr) = (k : A) := rfl

def pwr {n : Nat} (u : PTm n) : Nat → PTm n
  | 0 => succ zero
  | k+1 => pwr u k * u

def tm {n : Nat} (v : Fin 4 → PTm n) : Expr → PTm n
  | .var i => v i
  | .lit a => PTm.num a
  | .add a b => tm v a + tm v b
  | .mul a b => tm v a * tm v b
  | .pow a k => pwr (tm v a) k

private theorem mk_pwr {n : Nat} (Γ : List (Fm PTm n)) (u : PTm n) (k : Nat) :
    Q.mk Γ (pwr u k) = (Q.mk Γ u)^k := by
  induction k with
  | zero => simp [pwr, Q.mk_succ, Q.mk_zero]
  | succ k ih => simp only [pwr, Q.mk_mul, ih, pow_succ]

private theorem mk_tm {n : Nat} (Γ : List (Fm PTm n)) (v : Fin 4 → PTm n) (a : Expr) :
    Q.mk Γ (tm v a) = ev (fun i => Q.mk Γ (v i)) a := by
  induction a with
  | var i => rfl
  | lit k => exact Q.mk_num k
  | add a b ha hb => simp only [tm, ev, Q.mk_add, ha, hb]
  | mul a b ha hb => simp only [tm, ev, Q.mk_mul, ha, hb]
  | pow a k ha => simp only [tm, ev, mk_pwr, ha]

private abbrev r := Expr.var 0
private abbrev s := Expr.var 1
private abbrev x := Expr.var 2
private abbrev y := Expr.var 3
private def den : Expr := r+r+s
private def phaseDen : Expr := x+y
private def gap : Expr := r+s

def lhs (negative : Bool) : Expr :=
  let phaseGap := if negative then x+x+y else y
  let u := gap^2*phaseDen+2*den*r*phaseGap
  let v := gap^2*phaseDen^2+4*den*r*y*(x+x+y)
  gap^6*u^4*v

def rhs : Expr := den^16*phaseDen^6

private def plusTable : List (Nat × Nat × Nat) := [
  (1,0,4),
  (1,1,32),
  (1,2,104),
  (1,3,176),
  (1,4,164),
  (1,5,80),
  (1,6,16),
  (2,0,112),
  (2,1,880),
  (2,2,2792),
  (2,3,4576),
  (2,4,4096),
  (2,5,1904),
  (2,6,360),
  (3,0,1468),
  (3,1,11328),
  (3,2,35128),
  (3,3,55920),
  (3,4,48348),
  (3,5,21616),
  (3,6,3920),
  (4,0,11948),
  (4,1,90552),
  (4,2,274780),
  (4,3,426032),
  (4,4,357620),
  (4,5,155064),
  (4,6,27300),
  (5,0,67524),
  (5,1,502656),
  (5,2,1494408),
  (5,3,2262736),
  (5,4,1852900),
  (5,5,784784),
  (5,6,135408),
  (6,0,280640),
  (6,1,2052240),
  (6,2,5985048),
  (6,3,8872992),
  (6,4,7119024),
  (6,5,2962960),
  (6,6,504504),
  (7,0,885948),
  (7,1,6365536),
  (7,2,18232696),
  (7,3,26532752),
  (7,4,20939292),
  (7,5,8605168),
  (7,6,1452880),
  (8,0,2162738),
  (8,1,15271964),
  (8,2,43015702),
  (8,3,61593000),
  (8,4,47976126),
  (8,5,19540092),
  (8,6,3281850),
  (9,0,4115148),
  (9,1,28569312),
  (9,2,79230296),
  (9,3,111880784),
  (9,4,86263980),
  (9,5,34917168),
  (9,6,5845840),
  (10,0,6101456),
  (10,1,41666128),
  (10,2,113914488),
  (10,3,158972832),
  (10,4,121626560),
  (10,5,49024976),
  (10,6,8192184),
  (11,0,6989780),
  (11,1,46980992),
  (11,2,126784744),
  (11,3,175200016),
  (11,4,133266676),
  (11,5,53567696),
  (11,6,8941296),
  (12,0,6074076),
  (12,1,40215096),
  (12,2,107256764),
  (12,3,147019376),
  (12,4,111356196),
  (12,5,44679544),
  (12,6,7452900),
  (13,0,3874700),
  (13,1,25293376),
  (13,2,66752664),
  (13,3,90901680),
  (13,4,68640428),
  (13,5,27508656),
  (13,6,4586960),
  (14,0,1712480),
  (14,1,11033840),
  (14,2,28849576),
  (14,3,39081952),
  (14,4,29446960),
  (14,5,11792624),
  (14,6,1965960),
  (15,0,468788),
  (15,1,2984928),
  (15,2,7741160),
  (15,3,10444016),
  (15,4,7857300),
  (15,5,3145168),
  (15,6,524272),
  (16,0,59911),
  (16,1,377466),
  (16,2,972065),
  (16,3,1307340),
  (16,4,982521),
  (16,5,393178),
  (16,6,65535)]
private def minusTable : List (Nat × Nat × Nat) := [
  (1,0,4),
  (1,1,16),
  (1,2,24),
  (1,3,16),
  (1,4,4),
  (2,0,112),
  (2,1,464),
  (2,2,712),
  (2,3,480),
  (2,4,128),
  (2,5,16),
  (2,6,8),
  (3,0,1468),
  (3,1,6288),
  (3,2,9928),
  (3,3,6864),
  (3,4,1980),
  (3,5,448),
  (3,6,224),
  (4,0,11948),
  (4,1,52824),
  (4,2,86140),
  (4,3,61808),
  (4,4,19508),
  (4,5,5848),
  (4,6,2884),
  (5,0,67524),
  (5,1,307632),
  (5,2,519288),
  (5,3,390128),
  (5,4,135556),
  (5,5,47168),
  (5,6,22624),
  (6,0,280640),
  (6,1,1315440),
  (6,2,2301048),
  (6,3,1820192),
  (6,4,696624),
  (6,5,262448),
  (6,6,120792),
  (7,0,885948),
  (7,1,4265840),
  (7,2,7734216),
  (7,3,6459056),
  (7,4,2712124),
  (7,5,1064384),
  (7,6,464352),
  (8,0,2162738),
  (8,1,10680892),
  (8,2,20060342),
  (8,3,17692136),
  (8,4,8094974),
  (8,5,3239452),
  (8,6,1325786),
  (9,0,4115148),
  (9,1,20812464),
  (9,2,40446056),
  (9,3,37612784),
  (9,4,18596940),
  (9,5,7502272),
  (9,6,2857376),
  (10,0,6101456),
  (10,1,31551344),
  (10,2,63340568),
  (10,3,61930912),
  (10,4,32796480),
  (10,5,13260208),
  (10,6,4674712),
  (11,0,6989780),
  (11,1,36896368),
  (11,2,76361624),
  (11,3,78203056),
  (11,4,43968276),
  (11,5,17769024),
  (11,6,5782560),
  (12,0,6074076),
  (12,1,32673816),
  (12,2,69550364),
  (12,3,74283056),
  (12,4,43972836),
  (12,5,17744088),
  (12,6,5329604),
  (13,0,3874700),
  (13,1,21203024),
  (13,2,46300904),
  (13,3,51336592),
  (13,4,31752204),
  (13,5,12790464),
  (13,6,3553312),
  (14,0,1712480),
  (14,1,9515920),
  (14,2,21259976),
  (14,3,24357856),
  (14,4,15633072),
  (14,5,6287184),
  (14,6,1621992),
  (15,0,468788),
  (15,1,2640528),
  (15,2,6019160),
  (15,3,7094224),
  (15,4,4695924),
  (15,5,1886016),
  (15,6,454304),
  (16,0,59911),
  (16,1,341466),
  (16,2,792065),
  (16,3,956300),
  (16,4,649401),
  (16,5,260538),
  (16,6,58975)]

private def row (a : Nat × Nat × Nat) : Expr :=
  .lit a.2.2 * r^a.1 * s^(16-a.1) * x^a.2.1 * y^(6-a.2.1)

private def slack (l : List (Nat × Nat × Nat)) : Expr :=
  l.foldr (fun a b => row a+b) 0

-- The two fixed polynomial identities are checked in a semiring with arbitrary inputs.
set_option maxRecDepth 15000
set_option maxHeartbeats 0

private theorem cert (negative : Bool) {A : Type} [CommSemiring A] (v : Fin 4 → A) :
    ev v rhs = ev v (lhs negative) + ev v (slack (if negative then minusTable else plusTable)) := by
  cases negative <;>
    simp only [rhs, lhs, den, phaseDen, gap, plusTable, minusTable, slack, row,
      List.foldr, Bool.false_eq_true, if_false, if_true,
      evA, evM, evP, r, s, x, y, ev, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_zero]
      <;> ring

/-- Each sign gives an empty-premise object derivation for arbitrary four object terms. -/
theorem localFactor {n : Nat} {Γ : List (Fm PTm n)} (v : Fin 4 → PTm n) (negative : Bool) :
    Γ ⊢[PRAAx] le (tm v (lhs negative)) (tm v rhs) := by
  apply le_of_eq_add (d := tm v (slack (if negative then minusTable else plusTable)))
  apply Q.exact
  simp only [Q.mk_add, mk_tm]
  exact cert negative _

def statement (negative : Bool) := univ 4
    (le (tm (fun i => (Syn.var i : PTm 4)) (lhs negative))
        (tm (fun i => (Syn.var i : PTm 4)) rhs))

theorem positive_phase_closed : Prf PRAAx [] (statement false) :=
  closeUniv 4 (localFactor _ false)

theorem negative_phase_closed : Prf PRAAx [] (statement true) :=
  closeUniv 4 (localFactor _ true)

#print axioms positive_phase_closed
#print axioms negative_phase_closed
end GRHPort.EulerEntry

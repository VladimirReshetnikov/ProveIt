import IPRADerivations.AnalyticNumberTheory.Riemann.PolynomialCode
import IPRADerivations.AnalyticNumberTheory.Riemann.ArithmeticReading
import IPRADerivations.Core.BoundedSums

namespace GRHPort.CompositeWitness
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {ctx : List String}

private theorem readLe (a b : E ctx) (x) :
    denote (leB a b) x = (if denote a x ≤ denote b x then 1 else 0) := by
  change value isZeroR _ = _
  rw [value_isZeroR]
  change (if denote (a-b) x = 0 then 1 else 0) = _
  simp [ev_sub, Nat.sub_eq_zero_iff_le]

private theorem readEq (a b : E ctx) (x) :
    denote (eqB a b) x = (if denote a x = denote b x then 1 else 0) := by
  simp only [eqB,ev_mul,readLe]
  split <;> split <;> split <;> omega

private theorem readClip (a : E ctx) (x) :
    denote (call clipR [a]) x = bit (denote a x) := value_clipR _
private theorem readZero (a : E ctx) (x) :
    denote (call isZeroR [a]) x = (if denote a x = 0 then 1 else 0) := value_isZeroR _
private theorem readIte (t a b : E ctx) (x) :
    denote (iteE t a b) x = (if denote t x = 0 then denote b x else denote a x) := by
  simp only [iteE, ev_add, ev_mul, readClip, readZero, bit]
  split <;> simp
private theorem readDigit (a b c : E ctx) (x) :
    denote (digitE a b c) x = (denote a x / (denote b x ^ denote c x)) % denote b x := by
  simp only [digitE, denote_modE, denote_divE]
  exact congrArg (fun t => denote a x / t % denote b x) (ev_pow b c x)
private theorem readSum (name : String) (b : E ctx) (f : E (name :: ctx)) (x) :
    denote (sumTo name b f) x = overRange 0 (fun j a => a + denote f (Fin.cases j x)) (denote b x) := rfl
private theorem readAll (name : String) (b : E ctx) (f : E (name :: ctx)) (x) :
    denote (allTo name b f) x = overRange 1 (fun j a => a * bit (denote f (Fin.cases j x))) (denote b x) := rfl
private theorem readAny (name : String) (b : E ctx) (f : E (name :: ctx)) (x) :
    denote (anyTo name b f) x = overRange 0 (fun j a => bit (a + denote f (Fin.cases j x))) (denote b x) := rfl
private theorem readVar (s : String) (h : ctx.idxOf s < ctx.length) (x) :
    denote (v s h) x = x ⟨ctx.idxOf s,h⟩ := rfl
private theorem readCall3 (a b c : E ctx) (x) :
    denote (call irred [a,b,c]) x = value irred ![denote a x,denote b x,denote c x] := by
  change value irred _ = value irred _
  congr 1; funext j; fin_cases j <;> rfl
private theorem readCall4 (a b c d : E ctx) (x) :
    denote (call monicAt [a,b,c,d]) x = value monicAt ![denote a x,denote b x,denote c x,denote d x] := by
  change value monicAt _ = value monicAt _
  congr 1; funext j; fin_cases j <;> rfl
private theorem readCall5 (a b c d g : E ctx) (x) :
    denote (call divides [a,b,c,d,g]) x = value divides ![denote a x,denote b x,denote c x,denote d x,denote g x] := by
  change value divides _ = value divides _
  congr 1; funext j; fin_cases j <;> rfl
private theorem readCall6 (a b c d g h : E ctx) (x) :
    denote (call productEquals [a,b,c,d,g,h]) x = value productEquals ![denote a x,denote b x,denote c x,denote d x,denote g x,denote h x] := by
  change value productEquals _ = value productEquals _
  congr 1; funext j; fin_cases j <;> rfl

private def coeff (p d w j : Nat) :=
  if j=d then 1 else if j+1≤d then (w/(p^j))%p else 0
private theorem coeffEq (x : Fin 4 → Nat) :
    value monicAt x = coeff (x 0) (x 1) (x 2) (x 3) := by
  unfold monicAt
  rw [value_program]
  simp only [readIte,readEq,readLe,ev_add,readDigit,readVar]
  change (if (if x 3 = x 1 then 1 else 0) = 0 then
    (if (if x 3 + 1 ≤ x 1 then 1 else 0) = 0 then 0 else x 2 / x 0 ^ x 3 % x 0)
    else 1) = _
  by_cases a : x 3 = x 1 <;> by_cases b : x 3 + 1 ≤ x 1 <;> simp [a,b,coeff]
private def tally (n : Nat) (f : Nat → Nat) := overRange 0 (fun i a => a + f i) n
private def allB (n : Nat) (f : Nat → Nat) := overRange 1 (fun i a => a * bit (f i)) n
private def anyB (n : Nat) (f : Nat → Nat) := overRange 0 (fun i a => bit (a + f i)) n
private def prodV (p e a h b w : Nat) :=
  allB (e+h+1) fun j =>
    if (tally (j+1) fun i => coeff p e a i * coeff p h b (j-i)) % p = coeff p (e+h) w j then 1 else 0
private theorem prodVEq (x : Fin 6 → Nat) :
    value productEquals x = prodV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  unfold productEquals
  rw [value_program]
  simp only [readAll,readEq,denote_modE,readSum,ev_add,ev_sub,ev_mul,readCall4,coeffEq,readVar]
  rfl
private def divV (p e a d w : Nat) :=
  (if e≤d then 1 else 0) * anyB (p^(d-e)) (fun b => prodV p e a (d-e) b w)
private theorem divEq (x : Fin 5 → Nat) :
    value divides x = divV (x 0) (x 1) (x 2) (x 3) (x 4) := by
  unfold divides
  rw [value_program]
  simp only [ev_mul,readLe,readAny,ev_pow,readCall6,prodVEq,ev_sub,readVar]
  rfl
private def irrV (p e a : Nat) :=
  (if 1≤e then 1 else 0) * allB (e-1) (fun t => allB (p^(t+1)) (fun b => if divV p (t+1) b e a=0 then 1 else 0))
private theorem irrEq (x : Fin 3 → Nat) :
    value irred x = irrV (x 0) (x 1) (x 2) := by
  unfold irred
  rw [value_program]
  simp only [ev_mul,readLe,readAll,readEq,ev_pow,readCall5,divEq,ev_sub,ev_add,readVar]
  rfl
private def sumV (p k d w : Nat) :=
  tally d fun t => (if k%(t+1)=0 then 1 else 0) * (t+1) *
    tally (p^(t+1)) (fun a => irrV p (t+1) a * divV p (t+1) a d w)
private theorem sumEq (x : Fin 4 → Nat) :
    value factorSum x = sumV (x 0) (x 1) (x 2) (x 3) := by
  unfold factorSum
  rw [value_program]
  simp only [readSum,ev_mul,readEq,denote_modE,ev_add,ev_pow,
    readCall3,irrEq,readCall5,divEq,readVar]
  rfl

/-- Two closed computations in the standard semantics of the literal compiled PR program. -/
theorem rawComposite (k : Nat) (hk : k = 1 ∨ k = 3) : value factorSum ![8,k,2,7] = 4 := by
  rw [sumEq]
  rcases hk with rfl | rfl <;> decide +kernel

#print axioms rawComposite
end GRHPort.CompositeWitness

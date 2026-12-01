import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.BoundedSums

/-! Native iPRA derivations for the secant sign of the quadratic smoothing
kernel. Variables of type PTm are terms of the repository's object language. -/
namespace GRHPort.QuadraticSmoothing
open_ipra exports
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev cube (a : PTm n) := a*a*a
private abbrev amgm (a b c : PTm n) :=
  le (num 27 * a*b*c) (cube (a+b+c))

private theorem sorted {a b c : PTm n}
    (h : Γ ⊢[PRAAx] le a b) (j : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] amgm a b c := by
  let v := monus b a
  let w := monus c b
  apply le_of_eq_add (d := num 9*a*(v*v+v*w+w*w) + cube (two*v+w))
  refine withEq (eq_add_of_le h) fun e => withEq (eq_add_of_le j) fun f => ?_
  apply deriveNat
  dsimp [cube, v, w]
  ipra_simps
  rw [f,e]
  ring

private theorem swapped {a b c : PTm n} (h : Γ ⊢[PRAAx] amgm a b c) :
    Γ ⊢[PRAAx] amgm b a c :=
  le_congr (by ipra_ring) (by unfold cube; ipra_ring) h

private theorem rotated {a b c : PTm n} (h : Γ ⊢[PRAAx] amgm a b c) :
    Γ ⊢[PRAAx] amgm b c a :=
  le_congr (by ipra_ring) (by unfold cube; ipra_ring) h

private theorem insert {a b c : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] amgm a b c := by
  refine .orE (le_total b c) (sorted h.wk Prf.hyp0) ?_
  refine .orE (le_total a c) ?_ ?_
  · exact rotated (swapped (sorted Prf.hyp0 Prf.hyp0.wk))
  · exact rotated (sorted Prf.hyp0 h.wk.wk)

theorem three_term_amgm (a b c : PTm n) : Γ ⊢[PRAAx] amgm a b c :=
  .orE (le_total a b) (insert Prf.hyp0) (swapped (insert Prf.hyp0))

private theorem cube_reflect {a b : PTm n} (h : Γ ⊢[PRAAx] le (cube a) (cube b)) :
    Γ ⊢[PRAAx] le a b := by
  refine .orE (lt_or_le b a) ?_ Prf.hyp0
  have step : (lt b a :: Γ) ⊢[PRAAx] lt b a := Prf.hyp0
  have pos : (lt b a :: Γ) ⊢[PRAAx] lt zero a := lt_of_le_of_lt (zero_le b) step
  have inc : (lt b a :: Γ) ⊢[PRAAx] lt (cube b) (cube a) :=
    lt_of_le_of_lt (mul_le_mul_left (b*b) (le_of_lt step))
      (Order.mul_lt_mul_right pos (Common.sq_lt_sq step))
  exact le_lt_absurd _ h.wk inc

private abbrev p (k : PTm n) := k * succ k
private abbrev v (k : PTm n) := p k * succ (two*k)

/-- For x=A/M and y=B/M the following inequality is the secant sign
after multiplication of the secant by 6 A B M. It holds for all naturals, including the zero boundary cases. -/
theorem secant_clear (k a b m : PTm n) : Γ ⊢[PRAAx]
    le (num 6*p k*a*b*m) (v k*(a+b)*a*b + two*cube m) := by
  let u := v k*a*a*b
  let z := v k*a*b*b
  let w := two*cube m
  have h : Γ ⊢[PRAAx] le (cube (num 6*p k*a*b*m)) (num 27*u*z*w) := by
    apply le_of_eq_add (d := num 54 * p k * p k * cube a * cube b * cube m)
    dsimp [u,z,w,v,p,cube]
    ipra_ring
  apply cube_reflect
  refine le_congr (.eqRefl _) ?_ (le_trans h (three_term_amgm u z w))
  dsimp [u,z,w,cube]
  ipra_ring

def secant_body : Fm PTm 4 := le (num 6*p (var 0)*(var 1)*(var 2)*(var 3))
    (v (var 0)*((var 1)+(var 2))*(var 1)*(var 2) + two*cube (var 3))

theorem secant_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    Fm.all (Fm.all (Fm.all (Fm.all secant_body))) :=
  .allI (.allI (.allI (.allI (secant_clear (var 0) (var 1) (var 2) (var 3)))))

private abbrev square (a : PTm n) := a*a
private abbrev fourth (a : PTm n) := square (square a)
private abbrev secondBody : PTm 2 := square (succ (var 0))
private abbrev fourthBody : PTm 2 := fourth (succ (var 0))
private abbrev sum2 (k : PTm n) := ap2 (sumF secondBody) k zero
private abbrev sum4 (k : PTm n) := ap2 (sumF fourthBody) k zero

private theorem next2 (k : PTm n) :
    Γ ⊢[PRAAx] sum2 (succ k) ≐ sum2 k + square (succ k) := by
  simpa [inst2, secondBody, square] using sum_succ' (Γ := Γ) secondBody k zero

private theorem next4 (k : PTm n) :
    Γ ⊢[PRAAx] sum4 (succ k) ≐ sum4 k + fourth (succ k) := by
  simpa [inst2, fourthBody, fourth, square] using sum_succ' (Γ := Γ) fourthBody k zero

private abbrev secondF : Fm PTm 1 := num 6 * sum2 (var 0) ≐
  var 0 * succ (var 0) * succ (two * var 0)
private theorem second_lemma : ([] : List (Fm PTm 1)) ⊢[PRAAx] secondF := by
  ipra_ind [secondF, sum2, subst_ap2]
  · refine withEq (sum_zero secondBody (zero : PTm 0)) fun e => ?_
    apply deriveNat; ipra_simps; rw [e]; ring
  · let k : PTm 1 := var 0
    have h : [secondF] ⊢[PRAAx] num 6 * sum2 k ≐ k * succ k * succ (two*k) := Prf.hyp0
    ipra_lc natEq h + 6 * natEq (next2 (Γ := [secondF]) k)

private abbrev fourthF : Fm PTm 1 := num 30 * sum4 (var 0) + var 0 ≐
  num 6 * fourth (var 0) * var 0 + num 15 * fourth (var 0) + num 10 * cube (var 0)
private theorem fourth_lemma : ([] : List (Fm PTm 1)) ⊢[PRAAx] fourthF := by
  ipra_ind [fourthF, sum4, subst_ap2, fourth, square, cube]
  · refine withEq (sum_zero fourthBody (zero : PTm 0)) fun e => ?_
    apply deriveNat; ipra_simps; rw [e]; ring
  · let k : PTm 1 := var 0
    have h : [fourthF] ⊢[PRAAx] num 30 * sum4 k + k ≐
      num 6 * fourth k * k + num 15 * fourth k + num 10 * cube k := Prf.hyp0
    ipra_lc natEq h + 30 * natEq (next4 (Γ := [fourthF]) k)

private abbrev massF : Fm PTm 1 :=
   num 30 * ((var 0) * fourth (var 0) + sum4 (var 0)) +
     num 15 * fourth (var 0) + var 0 ≐
     num 60 * square (var 0) * sum2 (var 0) + num 16 * fourth (var 0) * var 0

/-- Cleared exact sum of all the smoothed square contributions. -/
theorem square_mass_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all massF := by
  apply Prf.allI
  change ([] : List (Fm PTm 1)) ⊢[PRAAx] massF
  let k : PTm 1 := var 0
  have s2 : ([] : List (Fm PTm 1)) ⊢[PRAAx] num 6 * sum2 k ≐
      k * succ k * succ (two*k) := second_lemma
  have s4 : ([] : List (Fm PTm 1)) ⊢[PRAAx] num 30 * sum4 k + k ≐
      num 6 * fourth k * k + num 15 * fourth k + num 10 * cube k := fourth_lemma
  dsimp only [k,fourth,cube,square] at s2 s4
  dsimp only [massF,fourth,cube,square]
  ipra_lc natEq s4 - 10 * (𝔞 (var 0 : PTm 1))^2 * natEq s2

#print axioms square_mass_closed
#print axioms three_term_amgm
#print axioms secant_closed
end GRHPort.QuadraticSmoothing

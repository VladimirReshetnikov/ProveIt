import LogFloor
import OptionalRoot

namespace GRHPort.LogFloor
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann RiemannIPRA
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num)
open GRHPort.Scan GRHPort.Compiler
open scoped Fm

abbrev sourceArgs (cut : PTm 2) : Env 5 2 :=
  five (degreeTm (Syn.var 1)) zero zero (num 1) cut
abbrev Araw := app primeProduct (sourceArgs (num 2 * cutoffTm (Syn.var 0)))
abbrev Braw := app primeProduct (sourceArgs (cutoffTm (Syn.var 0)))

/-- A pair of signed inequalities about literal raw products is sufficient
to give an intuitionistic proof of the exact original closed sentence. -/
theorem packet_from_raw_products
    (forward : Prf PRAAx [] (le (Araw+Araw) ((Braw*Braw)*P priceAt)))
    (backward : Prf PRAAx [] (le (Braw*Braw) (Araw*P priceAt))) :
    Prf PRAAx [] RiemannIPRA.GRH := by
  have h := rawSigned _ _ _ forward backward
  exact packet_from_signed_bounds (.andE₁ h) (.andE₂ h)

#print axioms packet_from_raw_products
end GRHPort.LogFloor

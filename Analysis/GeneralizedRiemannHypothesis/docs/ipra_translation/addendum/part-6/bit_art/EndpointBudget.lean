import RawEndpoint
namespace GRHPort.LogFloor
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann RiemannIPRA
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num)
open GRHPort.Scan GRHPort.Compiler
open scoped Fm

abbrev nearT := sourceArgs (cutoffTm (Syn.var 0))
abbrev farT := sourceArgs (num 2 * cutoffTm (Syn.var 0))
abbrev nearLog := app logProduct nearT
abbrev farLog := app logProduct farT

/-- Both price-buffered signed bounds at the original input imply the closed endpoint
    through exactly the raw-product receiver used in this translation. -/
theorem packet_from_buffered_budgets
    (plus : Prf PRAAx [] (le (succ (succ farLog)) ((nearLog+nearLog)+priceAt)))
    (minus : Prf PRAAx [] (le (succ (succ (nearLog+nearLog))) (farLog+priceAt))) :
    Prf PRAAx [] RiemannIPRA.GRH := by
  have h := bufferedProducts farT nearT priceAt plus minus
  exact packet_from_raw_products h.andE₁ h.andE₂

#print axioms packet_from_buffered_budgets
end GRHPort.LogFloor

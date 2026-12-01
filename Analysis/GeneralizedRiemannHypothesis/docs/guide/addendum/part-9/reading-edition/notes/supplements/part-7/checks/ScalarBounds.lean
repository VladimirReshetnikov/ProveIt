import Lean

/- Integer certificates for the scalar elimination after clearing
   denominators. Each variable can represent a product at the indicated
   step, with nH = n*H, rE = r*E and similar notation.
   The same inequalities over reals follow by addition and nonnegative
   scalar multiplication, as in the manuscript. -/
namespace GuideRepair

theorem cancel_budget (nH rH nE rE nRem gain cost : Int)
    (hH : nH ≤ rH) (hE : nE ≤ rE) (hCost : 33*cost ≤ 40*rE)
    (hComp : rH - 3*rE + gain ≤ nH - nRem + nE + gain + 2*cost) :
    33*nRem ≤ 212*rE := by omega

theorem terminal (nRem rE nE : Int)
    (h : 33*nRem ≤ 212*rE) (hFill : 2000*rE ≤ 2001*nE)
    (hPos : 0 ≤ nE) : 2*nRem ≤ 13*nE := by omega

theorem variance (moment loss overlap trace varianceValue : Int)
    (hm : moment ≤ 9*loss) (ht : -overlap-5*loss ≤ trace)
    (hv : varianceValue = moment-2*trace) :
    varianceValue ≤ 19*loss+2*overlap := by omega

end GuideRepair

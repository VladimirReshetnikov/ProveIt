import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalAcceptance

/-! # The actual bounded principal report family in iPRA -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalFamily

open_ipra
open ReportGridAcceptance
  (principalAt principalFamilyBitUpTo principalFamilyBit principalFamily_verify_upTo)
open CountedDiskPrincipalAcceptance (leftRootClearance report_accepts_of_root_clearance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact live row context of the divisor scan, in binder order. -/
def divisorRowContext (m U : PTm n) (Γ : List (Fm PTm n)) : List (Fm PTm (n+1)) :=
  (rem (Syn.shift m) (var 0) ≐ zero) ::
    le one (var 0) :: lt (var 0) (Syn.shift (succ U)) :: Γ.map Fm.shift

/-- Compile the two open report derivations at an arbitrary divisor index
into the original bounded executable family bit. -/
theorem family_of_rows (m U N : PTm n)
    (first : divisorRowContext m U Γ ⊢[PRAAx] principalAt (var 0) (Syn.shift N) (Syn.shift N) ≐ one)
    (second : divisorRowContext m U Γ ⊢[PRAAx] principalAt (var 0) (Syn.shift N) (two*Syn.shift N) ≐ one) :
    Γ ⊢[PRAAx] principalFamilyBitUpTo m U N ≐ one :=
  (principalFamily_verify_upTo m U N).iffMpr
    (.allI (.impI (.impI (.impI (.andI first second)))))

/-- Read the two accepted cutoffs at the same open divisor row. -/
theorem rows_of_family (m U N : PTm n) (ok : Γ ⊢[PRAAx] principalFamilyBitUpTo m U N ≐ one) :
    divisorRowContext m U Γ ⊢[PRAAx]
      (principalAt (var 0) (Syn.shift N) (Syn.shift N) ≐ one) ⋏
      (principalAt (var 0) (Syn.shift N) (two*Syn.shift N) ≐ one) := by
  let Δ := divisorRowContext m U Γ
  let q : PTm (n+1) := var 0
  let A := Syn.shift N
  let cutoffs := (principalAt q A A ≐ one) ⋏ (principalAt q A (two*A) ≐ one)
  have row := ((principalFamily_verify_upTo m U N).iffMp ok).allOpen
  have row' : Δ ⊢[PRAAx] lt q (Syn.shift (succ U)) ⟶ le one q ⟶
      (rem (Syn.shift m) q ≐ zero) ⟶ cutoffs := row.wk.wk.wk
  exact ((row'.impE hyp2).impE Prf.hyp1).impE Prf.hyp0

/-- It suffices to pay the actual principal left clearances at the two
cutoffs in the live divisor context of the original finite scan. -/
theorem family_of_clearances (m U N : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (first : leftRootClearance (var 0) (Syn.shift N) (Syn.shift N) (divisorRowContext m U Γ))
    (second : leftRootClearance (var 0) (Syn.shift N) (two*Syn.shift N) (divisorRowContext m U Γ)) :
    Γ ⊢[PRAAx] principalFamilyBitUpTo m U N ≐ one := by
  let Δ := divisorRowContext m U Γ
  let q : PTm (n+1) := var 0
  let A := Syn.shift N
  have hq : Δ ⊢[PRAAx] le one q := Prf.hyp1
  have size : Δ ⊢[PRAAx] le (num 100) A := by
    simpa only [Δ,A,divisorRowContext,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hN.shift.wk.wk.wk
  have twoSize : Δ ⊢[PRAAx] le (num 100) (two*A) :=
    le_trans size (le_congr (one_mul A) (.eqRefl _) (mul_le_mul_right A (Common.one_le_succ one)))
  exact family_of_rows m U N
    (report_accepts_of_root_clearance q A A hq size size first)
    (report_accepts_of_root_clearance q A (two*A) hq size twoSize second)

/-- The full bounded divisor family is the specialization at the modulus. -/
theorem full_family_of_clearances (m N : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (first : leftRootClearance (var 0) (Syn.shift N) (Syn.shift N) (divisorRowContext m m Γ))
    (second : leftRootClearance (var 0) (Syn.shift N) (two*Syn.shift N) (divisorRowContext m m Γ)) :
    Γ ⊢[PRAAx] principalFamilyBit m N ≐ one :=
  family_of_clearances m m N hN first second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalFamily

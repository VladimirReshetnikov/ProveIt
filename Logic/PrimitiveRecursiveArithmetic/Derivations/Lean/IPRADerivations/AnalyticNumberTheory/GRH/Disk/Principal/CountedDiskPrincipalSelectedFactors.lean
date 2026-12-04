import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalNormalizedRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskNormalizedRootPartition
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorNormalization

/-! The actual selected and outward roots supply the literal counted
factorization and its polynomial remainder in the principal chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalSelectedFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskBlaschkeFactorization (linearBody linearProduct linear_at)
open CountedDiskMercatorFactor (chartPoint)
open CountedDiskMercatorNormalization (affineProduct remainder_normalized)
open CountedDiskMercatorSchedule (outsideRoots)
open CountedDiskNormalizedRootPartition (filtered_canonical selected outward selected_radii outward_radii linear_partition)
open CountedDiskPrincipalNormalizedRoots (packet chartLeading normalized_canonical reference_normalized_product)
open CountedDiskPrincipalSplitChart (reference)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReconstruction (reconstruct reconstruct_length factors factors_zero factors_succ product_evaluation)
open GaussianRationalSyntheticDivision (canonicalCoefficients qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrincipalTaylorSplit (status)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectedRoots (q J t c : PTm n) : PTm n := selected (packet q J t c)
def outwardRoots (q J t c : PTm n) : PTm n := outward (packet q J t c)

theorem selected_root_radii (q J t c : PTm n) :
    Γ ⊢[PRAAx] rootRadii (selectedRoots q J t c) (length (selectedRoots q J t c)) :=
  selected_radii _ (normalized_canonical _ _ _)

theorem outward_root_radii (q J t c : PTm n) : Γ ⊢[PRAAx] outsideRoots (outwardRoots q J t c) :=
  outward_radii _

theorem outward_root_canonical (q J t c : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (outwardRoots q J t c) :=
  filtered_canonical _ _ (normalized_canonical _ _ _)

private def reverseBody : PTm 2 := entry (var 1) (monus (length (var 1)) (succ (var 0)))
private def reverse (U : PTm n) : PTm n := sequence reverseBody (length U) U

ipra_subst reverse

private theorem double_index (N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] monus N (succ (monus N (succ i))) ≐ i :=
  (congrMonus (Totatives.split_lt hi) (.eqRefl _)).eqTrans (add_monus' _ _)

private theorem reversed_entry (U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length U)) :
    Γ ⊢[PRAAx] entry (reverse U) (monus (length U) (succ i)) ≐ entry U i := by
  let N := length U
  have h := sequence_decode reverseBody (x := U) (Common.monus_succ_lt N i hi)
  have e := entry_congr (.eqRefl U) (double_index N i hi)
  simpa [reverse, reverseBody, inst2] using
    (show Γ ⊢[PRAAx] entry (reverse U) (monus N (succ i)) ≐ entry U i from by
      have h' : Γ ⊢[PRAAx] entry (reverse U) (monus N (succ i)) ≐
          entry U (monus N (succ (monus N (succ i)))) := by
        simpa [reverse, reverseBody, inst2, N] using h
      exact h'.eqTrans e)

private theorem reversed_product (U z : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalReconstruction.product (reverse U) (length U) z ≐
      linearProduct U (length U) z := by
  let i : PTm (n+1) := var 0
  let V := Syn.shift U
  let y := Syn.shift z
  let law := factors (reverse V) (length V) y i ≐ linearProduct V i y
  suffices h : Γ ⊢[PRAAx] law.subst (Syn.inst (length U)) by
    simpa [law, V, y, i, GaussianRationalReconstruction.product] using h
  refine qfIndUpTo (length U) trivial ?_ ?_
  · have z₀ := (factors_zero (Γ := Γ) (reverse U) (length U) z).eqTrans
      (product_zero linearBody (pairT U z)).eqSymm
    simpa [law, V, y, i, linearProduct] using z₀
  · simp [law, V, y, i]
    refine .impI ?_
    let Δ := lt i (length V) :: law :: Γ.map Fm.shift
    have e : Δ ⊢[PRAAx] entry (reverse V) (monus (length V) (succ i)) ≐ entry V i :=
      reversed_entry V i Prf.hyp0
    have read := (linear_at (Γ := Δ) V y i).eqTrans (qsub_congr (.eqRefl _) e.eqSymm)
    simpa [Δ, i, V, y, law, Syn.shift, linearProduct] using (factors_succ (Γ := Δ) (reverse V) (length V) y i).eqTrans
      ((qmul_congr read.eqSymm Prf.hyp1).eqTrans
        ((qmul_commutative _ _).eqTrans
          (product_succ linearBody i (pairT V y)).eqSymm))

/-- The unselected factor keeps the original chart's leading scale. -/
def outsidePolynomial (q J t c : PTm n) : PTm n :=
  let U := outwardRoots q J t c
  let N := length U
  scaled (reconstruct (reverse U) N N) (chartLeading q J t)

theorem outside_length (q J t c : PTm n) :
    Γ ⊢[PRAAx] length (outsidePolynomial q J t c) ≐ succ (length (outwardRoots q J t c)) :=
  (scaled_length _ _).eqTrans (reconstruct_length _ _ _)

theorem outside_product (q J t c z : PTm n) :
    Γ ⊢[PRAAx] evaluate (outsidePolynomial q J t c) z ≐
      qmul (chartLeading q J t) (linearProduct (outwardRoots q J t c) (length (outwardRoots q J t c)) z) :=
  (evaluation_linearity _ _ _).eqTrans (qmul_congr (.eqRefl _)
    ((product_evaluation _ _ _).eqTrans (reversed_product _ _)))

theorem selected_factorization (q J t c z : PTm n) (hs : Γ ⊢[PRAAx] status q J t ≐ one) :
    let R := selectedRoots q J t c
    Γ ⊢[PRAAx] evaluate (reference q J t c) z ≐
      qmul (evaluate (outsidePolynomial q J t c) z) (linearProduct R (length R) z) := by
  intro R
  let U := outwardRoots q J t c
  let lead := chartLeading q J t
  let A := linearProduct R (length R) z
  let B := linearProduct U (length U) z
  have swap : Γ ⊢[PRAAx] qmul lead (qmul A B) ≐ qmul (qmul lead B) A :=
    (qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans (qmul_associative _ _ _).eqSymm
  exact (reference_normalized_product q J t c z hs).eqTrans
    ((qmul_congr (.eqRefl _) (linear_partition _ _)).eqTrans
      (swap.eqTrans (qmul_congr (outside_product q J t c z).eqSymm (.eqRefl _))))

/-- Feed the actual outward factors to the checked multiplicative
Mercator normalization of the counted remainder. -/
theorem remainder_readback (q J t c z : PTm n) :
    let R := selectedRoots q J t c
    let U := outwardRoots q J t c
    let C := outsidePolynomial q J t c
    let G := CountedDiskBlaschkeRemainderPolynomial.remainderBuffer C R (length U) (length R)
    Γ ⊢[PRAAx] evaluate G (chartPoint z) ≐ qmul (evaluate G qzero) (affineProduct R U z) := by
  intro R U C G
  exact remainder_normalized C R U (length U) (chartLeading q J t) z
    (outside_length q J t c) (outward_root_radii q J t c) (outward_root_canonical q J t c)
    (outside_product q J t c (chartPoint z)) (outside_product q J t c qzero)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalSelectedFactors

import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectedNormCaps

/-!
# The original finite projection in the source covolume observer

Each selected column uses the actual projected packet at the determinant
clock. The finite chain bound is converted to named order with the factor
from the original class and group counts. The source exponent comparison
then supplies the finite column bounds used by the determinant observer.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectedCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceProjectedCoordinates (projectedCoordinates projectionInputs projectionFactor)
open TerminalSourceProjectedCoordinateVariation (projectionObserverF projectionObserverData projectionPacketBounds
  projectionPacketDistances projection_observer_at projection_observer_inputs)
open TerminalSourceShortNormObserver (sourceData subst_sourceData source_norm_observations projected_source_real_sample_at)
open TerminalSourceShortObserver (rowData tables stacked_observations sourceClock subst_sourceClock source_observed_covolume
  source_caps_from_named_observations)
open TerminalSourceShortNorm (sourceShortNorm stackedRows subst_stackedRows)
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open TerminalSourceProjectionExponential (source_projection_charged_order)
open TerminalSourceProjectionLogCharge (combinedChargeF combinedChargeData projection_log_budget_of_source_count)
open TerminalRowGramVariation (entriesBounded)
open TerminalWeightedGramObserver (tablesBounded tablesRegular)
open TerminalWeightedGramNamedCovolume (singleData subst_singleData volumeData)
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN fraction)
open GaussianRadiusExponentialName (input data name_regular)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianNamedPositiveExponentialOrder (realOrder subst_realOrder positiveSamples)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianNameArithmetic (addF addData add_fast)
open GaussianNameEquivalence (cross_refl)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianGammaCanonicalExponent (constantF)
open GaussianRationalNaturalScale (naturalPoint)
open RationalArithmetic (add)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "exponential" => GaussianRadiusExponentialName.nameF
local notation "logarithm" => GaussianPositiveRationalLogarithm.logF
local notation "normName" => TerminalSourceShortNormObserver.nameF
local notation "detName" => TerminalWeightedGramObserver.nameF
local notation "unitWeight" => (one : PTm 2)

/-- Every selected column has the finite chain certificate for the literal
packet at the clock used to read the determinant. The outer variable is the
column and the inner variable is the output precision. -/
def finiteChainCaps (a g : PR 2) (F c b N k q delay z radius y E : PTm n) : Fm PTm n :=
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  .all (lt (var 0) (Syn.shift k) ⟶ .all (
    projectionInputs (sh F) (ap2 a (var 0+sh delay) (sh z)) (sh c) (sh b) (sh N) (sh q) (var 1)
      (add (fstT (ap2 (exponential g) (var 0) (data (sh radius) (sh y)))) (fraction (sh E) (unit (var 0))))))

ipra_subst finiteChainCaps [TerminalSourceProjectedCoordinates.subst_projectionInputs, GaussianCoefficientNameBounds.subst_unit,
  GaussianRadiusExponentialName.subst_data, GaussianEuclideanDistanceName.subst_fraction,
  RationalArithmetic.subst_add, Syn.subst_shift, Syn.shift_subst]

private def columnOrders (norm f : PR 2) (F c b N k S R C z radius y : PTm n) : Fm PTm n :=
  let sh (x : PTm n) := Syn.shift x
  .all (lt (var 0) (sh k) ⟶ realOrder norm (expF f)
    (sourceData (sh F) (sh c) (sh b) (sh N) (sh k) (sh S) (sh R) (sh C) (sh z) (var 0))
    (singleData (sh k) (sh radius) (sh y)))

ipra_subst columnOrders [subst_realOrder, subst_sourceData, subst_singleData, Syn.subst_shift, Syn.shift_subst]

set_option maxHeartbeats 500000 in
private theorem projected_column_orders (a g K f : PR 2)
    (F c b N k q S R A B z radius y E u finalRadius finalData : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q)
    (hg : Γ ⊢[PRAAx] input g radius y) (gr : Γ ⊢[PRAAx] realSamples g y)
    (hK : Γ ⊢[PRAAx] pointCN K u) (Kr : Γ ⊢[PRAAx] realSamples K u)
    (charge : Γ ⊢[PRAAx] realOrder logarithm K
      (GaussianPositiveRationalLogarithm.data (projectionFactor c q) one) u) :
    let a' := projectionObserverF a
    let z' := projectionObserverData c N k q z
    let r := q*(R*q)
    let v := q*(A*q+R*B)
    let d := rowData F c b N k z'
    (bounds : Γ ⊢[PRAAx] tablesBounded (tables a') (b*c) k (N*(S*r)) d) →
    (variation : Γ ⊢[PRAAx] tablesRegular (tables a') (b*c) k (N*(S*v)) d) →
    (finite : Γ ⊢[PRAAx] finiteChainCaps a g F c b N k q (sourceClock b c N k S r v) z radius y E) →
    (terminal : Γ ⊢[PRAAx] realOrder (exponential (addF K g)) (expF f)
       (data (GaussianNameBounds.U (addF K g) (addData u y)) (addData u y)) (singleData k finalRadius finalData)) →
    (Γ ⊢[PRAAx] columnOrders (normName (tables a')) f F c b N k S r v z' finalRadius finalData) := by
  intro a' z' r v d bounds variation finite terminal
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let Δ := lt (var 0) (sh k) :: Γ.map Fm.shift
  let j : PTm (n+1) := var 0
  let z₁ := projectionObserverData (sh c) (sh N) (sh k) (sh q) (sh z)
  let r₁ := sh q*(sh R*sh q)
  let v₁ := sh q*(sh A*sh q+sh R*sh B)
  let clock₁ := sourceClock (sh b) (sh c) (sh N) (sh k) (sh S) r₁ v₁
  let d₁ := sourceData (sh F) (sh c) (sh b) (sh N) (sh k) (sh S) r₁ v₁ z₁ j
  let norm := normName (tables a')
  have column : Δ ⊢[PRAAx] lt j (sh k) := Prf.hyp0
  have hb₁ : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le hb).wk
  have hg₁ : Δ ⊢[PRAAx] input g (sh radius) (sh y) := by
    simpa [Δ, sh, Fm.shift, Syn.shift] using hg.shift.wk
  have gr₁ : Δ ⊢[PRAAx] realSamples g (sh y) := by
    simpa [Δ, sh, Fm.shift, Syn.shift] using gr.shift.wk
  have hK₁ : Δ ⊢[PRAAx] pointCN K (sh u) := (GaussianEuclideanDistanceName.shift_pointCN hK).wk
  have Kr₁ : Δ ⊢[PRAAx] realSamples K (sh u) := by
    simpa [Δ, sh, Fm.shift, Syn.shift] using Kr.shift.wk
  have charge₁ : Δ ⊢[PRAAx] realOrder logarithm K
        (GaussianPositiveRationalLogarithm.data (projectionFactor (sh c) (sh q)) one) (sh u) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realOrder, GaussianPositiveRationalLogarithm.subst_data,
      TerminalSourceProjectedCoordinates.subst_projectionFactor, PTm.subst_succ, PTm.subst_zero] using charge.shift.wk
  have observed := source_norm_observations a' zero F c b N k S r v z' hb bounds variation
  have reg : Δ ⊢[PRAAx] pointCN norm d₁ := by
    simpa only [Δ, norm, j, d₁, r₁, v₁, z₁, sh, r, v, z', Syn.shift, PTm.subst_add, PTm.subst_mul,
      TerminalSourceProjectedCoordinateVariation.subst_projectionObserverData] using observed.2.wk.impE column
  let sh₁ (x : PTm n) := Syn.shift (sh x)
  let P := ap2 a (var 0+Syn.shift clock₁) (sh₁ z)
  have read : Δ.map Fm.shift ⊢[PRAAx] fstT (ap2 norm (var 0) (Syn.shift d₁)) ≐
      sourceShortNorm (sh₁ F) (projectedCoordinates P (sh₁ c) (sh₁ N) (sh₁ k) (sh₁ q))
        (sh₁ c) (sh₁ b) (sh₁ N) (sh₁ k) (Syn.shift j) := by
    simpa only [P, clock₁, d₁, r₁, v₁, z₁, sh₁, norm, a', Syn.shift, subst_sourceData, subst_sourceClock,
      PTm.subst_mul, PTm.subst_add, TerminalSourceProjectedCoordinateVariation.subst_projectionObserverData] using
      projected_source_real_sample_at a (var 0) (sh₁ F) (sh₁ c) (sh₁ b) (sh₁ N) (sh₁ k) (sh₁ q)
        (sh₁ S) (sh₁ R) (sh₁ A) (sh₁ B) (sh₁ z) (Syn.shift j) (Order.shift_one_le hb₁) (Order.shift_lt column)
  have fin : Δ.map Fm.shift ⊢[PRAAx]
      projectionInputs (sh₁ F) P (sh₁ c) (sh₁ b) (sh₁ N) (sh₁ q) (Syn.shift j)
        (add (fstT (ap2 (exponential g) (var 0) (data (sh₁ radius) (sh₁ y)))) (fraction (sh₁ E) (unit (var 0)))) := by
    have below : Δ ⊢[PRAAx] lt j (sh k) ⟶ .all
        (projectionInputs (sh₁ F) P (sh₁ c) (sh₁ b) (sh₁ N) (sh₁ q) (Syn.shift j)
          (add (fstT (ap2 (exponential g) (var 0) (data (sh₁ radius) (sh₁ y)))) (fraction (sh₁ E) (unit (var 0))))) := by
      simpa only [finiteChainCaps, Δ, P, clock₁, r₁, v₁, sh₁, j, sh, r, v, Syn.shift, subst_sourceClock,
        PTm.subst_mul, PTm.subst_add, Syn.subst_var, Fin.succ_zero_eq_one] using finite.allOpen.wk
    exact (below.impE column).allOpen
  have first := source_projection_charged_order norm g K (sh F) (sh c) (sh b) (sh N) (sh k) (sh q)
    j (sh radius) d₁ (sh y) (sh E) (sh u) P (Order.shift_one_le hc).wk (Order.shift_one_le hq).wk
    column reg hg₁ gr₁ hK₁ Kr₁ read fin charge₁
  have last : Δ ⊢[PRAAx] realOrder (exponential (addF K g)) (expF f)
      (data (GaussianNameBounds.U (addF K g) (addData (sh u) (sh y))) (addData (sh u) (sh y)))
      (singleData (sh k) (sh finalRadius) (sh finalData)) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realOrder, GaussianRadiusExponentialName.subst_data, subst_singleData,
      GaussianNameBounds.subst_U, GaussianNameArithmetic.subst_addData] using terminal.shift.wk
  simpa only [columnOrders, Δ, norm, j, d₁, r₁, v₁, z₁, sh, r, v, z', Syn.shift, PTm.subst_add, PTm.subst_mul,
    TerminalSourceProjectedCoordinateVariation.subst_projectionObserverData] using order_trans _ _ _ _ _ _ first last

set_option maxHeartbeats 500000 in
private theorem terminal_exponential_order (K g f : PR 2) (k u y radius z : PTm n)
    (hn : Γ ⊢[PRAAx] pointCN (addF K g) (addData u y))
    (hr : Γ ⊢[PRAAx] realSamples (addF K g) (addData u y))
    (hf : Γ ⊢[PRAAx] input f radius z) (fr : Γ ⊢[PRAAx] realSamples f z)
    (bound : Γ ⊢[PRAAx] realOrder (addF K g) f (addData u y) z) :
    Γ ⊢[PRAAx] realOrder (exponential (addF K g)) (expF f)
      (data (GaussianNameBounds.U (addF K g) (addData u y)) (addData u y)) (singleData k radius z) := by
  let h := addF K g
  let x := addData u y
  let R := GaussianNameBounds.U h x
  have hi := GaussianGammaFiniteApproximantName.exponential_input h x hn
  have order := GaussianNamedExponentialRealOrder.exponential_order h f R radius x z hi hf hr fr bound
  have right := GaussianBoundedIntegerExponentialSample.one_cross f (succ k) radius z hf (Common.one_le_succ k)
  exact GaussianNamedRealOrderTransport.transport (exponential h) (exponential h) (exponential f) (expF f)
    (data R x) (data R x) (data radius z) (singleData k radius z)
    (cross_refl _ _ (name_regular h R x hi)) (GaussianNameEquivalence.cross_symm _ _ _ _ right) order

set_option maxHeartbeats 500000 in
/-- The original projected packet bounds and finite chain certificates give
the named determinant upper bound at the final source exponent. The class
count and group order pay the original logarithmic projection charge. -/
theorem source_projected_observed_covolume (a g h K f : PR 2)
    (F c b N k q S R A B z radius y E u G classRadius classData finalRadius finalData : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hq : Γ ⊢[PRAAx] le one q) (hG : Γ ⊢[PRAAx] le one G) (divides : Γ ⊢[PRAAx] dvd q G)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (hg : Γ ⊢[PRAAx] input g radius y) (gr : Γ ⊢[PRAAx] realSamples g y)
    (hK : Γ ⊢[PRAAx] pointCN K u) (Kr : Γ ⊢[PRAAx] realSamples K u)
    (classInput : Γ ⊢[PRAAx] input h classRadius classData)
    (classReal : Γ ⊢[PRAAx] realSamples h classData)
    (classPositive : Γ ⊢[PRAAx] positiveSamples h classData)
    (count : Γ ⊢[PRAAx] realOrder constantF (exponential h) (naturalPoint c) (data classRadius classData))
    (budget : Γ ⊢[PRAAx] realOrder (combinedChargeF h) K (combinedChargeData G classData) u)
    (finalInput : Γ ⊢[PRAAx] input f finalRadius finalData)
    (finalReal : Γ ⊢[PRAAx] realSamples f finalData)
    (absorption : Γ ⊢[PRAAx] realOrder (addF K g) f (addData u y) finalData)
    (bound : Γ.map Fm.shift ⊢[PRAAx] projectionPacketBounds (ap2 a (var 0) (Syn.shift z))
      (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift q) (Syn.shift R))
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] projectionPacketDistances
      (ap2 a (var 1) (Syn.shift (Syn.shift z))) (ap2 a (var 0) (Syn.shift (Syn.shift z)))
      (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift q))
      (Syn.shift (Syn.shift A)*(unit (var 1)+unit (var 0))) (Syn.shift (Syn.shift B)*(unit (var 1)+unit (var 0)))
      (unit (var 1)*unit (var 0)))
    (finite : Γ ⊢[PRAAx] finiteChainCaps a g F c b N k q
      (sourceClock b c N k S (q*(R*q)) (q*(A*q+R*B))) z radius y E) :
    let a' := projectionObserverF a
    let z' := projectionObserverData c N k q z
    let r := q*(R*q)
    let v := q*(A*q+R*B)
    let d := TerminalWeightedGramObserver.data (b*c) k zero (sourceClock b c N k S r v) (rowData F c b N k z')
    Γ ⊢[PRAAx] realSamples (detName (tables a') unitWeight) d ⋏
      realOrder (detName (tables a') unitWeight) (expF f) d (volumeData k finalRadius finalData) := by
  intro a' z' r v d
  have observations := projection_observer_inputs a c N k q R A B z bound error
  have rows := stacked_observations a' F c b N k S r v z' hb hf observations.1 observations.2
  have charge := projection_log_budget_of_source_count h K c q G classRadius classData u
    hc hq hG divides classInput classReal classPositive count budget
  have terminal := terminal_exponential_order K g f k u y finalRadius finalData
    (add_fast K g u y hK hg.andE₁) (TerminalSourceProjectionExponential.add_real K g u y Kr gr) finalInput finalReal absorption
  have cols := projected_column_orders a g K f F c b N k q S R A B z radius y E u finalRadius finalData
    hb hc hq hg gr hK Kr charge rows.andE₁ rows.andE₂ finite terminal
  refine source_observed_covolume a' f F c b N k S r v z' finalRadius finalData two
    hb hc hf finalInput finalReal observations.1 observations.2 ?_
  let Δ := Γ.map Fm.shift
  let sh (x : PTm n) := Syn.shift x
  let p : PTm (n+1) := var 0
  let norm := normName (tables a')
  let d' := sourceData (Syn.shift (sh F)) (Syn.shift (sh c)) (Syn.shift (sh b)) (Syn.shift (sh N))
    (Syn.shift (sh k)) (Syn.shift (sh S)) (Syn.shift (sh r)) (Syn.shift (sh v)) (Syn.shift (sh z')) (var 0)
  have cols' : Δ ⊢[PRAAx] columnOrders norm f (sh F) (sh c) (sh b) (sh N) (sh k) (sh S) (sh r) (sh v)
      (sh z') (sh finalRadius) (sh finalData) := by
    simpa only [Δ, norm, sh, a', z', r, v, Fm.shift, Syn.shift, subst_columnOrders,
      TerminalSourceProjectedCoordinateVariation.subst_projectionObserverData, PTm.subst_mul, PTm.subst_add] using cols.shift
  have atColumn : Δ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift (sh k)) ⟶ realOrder norm (expF f) d'
      (singleData (Syn.shift (sh k)) (Syn.shift (sh finalRadius)) (Syn.shift (sh finalData))) := cols'.allOpen
  have read := source_norm_observations a' p (sh F) (sh c) (sh b) (sh N) (sh k) (sh S) (sh r) (sh v) (sh z')
    (Order.shift_one_le hb)
    (by simpa only [Δ, sh, Fm.shift, Syn.shift, TerminalWeightedGramObserver.subst_tablesBounded,
      TerminalSourceShortObserver.subst_rowData, PTm.subst_mul] using rows.andE₁.shift)
    (by simpa only [Δ, sh, Fm.shift, Syn.shift, TerminalWeightedGramObserver.subst_tablesRegular,
      TerminalSourceShortObserver.subst_rowData, PTm.subst_mul] using rows.andE₂.shift)
  have cap := source_caps_from_named_observations norm f p (sh F)
    (ap2 a' (p+sourceClock (sh b) (sh c) (sh N) (sh k) (sh S) (sh r) (sh v)) (sh z'))
    (sh c) (sh b) (sh N) (sh k) (sh finalRadius) (sh finalData) d' read.1 atColumn
  simpa only [Δ, p, sh, Syn.shift, subst_sourceClock, PTm.subst_succ, PTm.subst_zero] using cap


/-- Each determinant sample reads the Gram matrix of the literal projected
packet at the shared precision, with the original filling and class counts. -/
theorem source_projected_determinant_sample_at (a : PR 2) (p F c b N k q S R A B z : PTm n) :
    let a' := projectionObserverF a
    let z' := projectionObserverData c N k q z
    let r := q*(R*q)
    let v := q*(A*q+R*B)
    let delay := sourceClock b c N k S r v
    let P := ap2 a (p+delay) z
    let d := TerminalWeightedGramObserver.data (b*c) k zero delay (rowData F c b N k z')
    Γ ⊢[PRAAx] ap2 (detName (tables a') unitWeight) p d ≐
      scalarDet (weightedGram unitWeight (stackedRows F (projectedCoordinates P c N k q) c b N k)
        (b*c) k zero) k := by
  intro a' z' r v delay P d
  apply (TerminalSourceShortObserver.source_sample_at a' p F c b N k S r v z').eqTrans
  ipra_congr (scalarDet (weightedGram unitWeight
    (stackedRows (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) (var 3*var 2) (var 5) zero) (var 5) : PTm 6)
    with [.eqRefl F, projection_observer_at a (p+delay) c N k q z, .eqRefl c, .eqRefl b, .eqRefl N, .eqRefl k]
    using [subst_scalarDet, subst_weightedGram, subst_stackedRows, PTm.subst_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectedCovolume

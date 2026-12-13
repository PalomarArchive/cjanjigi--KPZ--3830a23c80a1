-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import KPZHorizon.Frozen.DifferenceLaw.IsDifferenceHalfIntegral
public import KPZHorizon.Frozen.DifferenceLaw.DifferenceDrift
public import KPZHorizon.Frozen.DifferenceLaw.HorizonHalfDifference
public import KPZHorizon.Frozen.DifferenceLaw.DifferenceGammaProfile
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import KPZHorizon.Provider.DifferenceLaw.HorizonDifferenceHalfLineLaw

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues
open scoped NNReal

universe u

namespace KPZHorizon

theorem horizon_difference_half_line_law (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P)
    (lam : OrderedDrifts 2) {Ω : Type u} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B Q) :
    ∃ (X : Ω → {x : ℝ // 0 < x}) (Y : Ω → NonnegativeHalfIntegralPath),
      HasLaw (fun ω => (X ω).1)
        (gammaMeasure (differenceDrift lam * β.1⁻¹) (β.1 ^ 2)⁻¹) Q ∧
      AEMeasurable Y Q ∧
      IndepFun (fun ω => (X ω).1) (fun ω => (Y ω).1) Q ∧
      (∀ᵐ ω ∂Q, is_difference_half_integral β (differenceDrift lam) (B ω) (Y ω)) ∧
      IdentDistrib (horizonHalfDifference lam)
        (fun ω => differenceGammaProfile β (X ω) (Y ω)) P Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.horizon_difference_half_line_law_provider β P hP lam Q B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END

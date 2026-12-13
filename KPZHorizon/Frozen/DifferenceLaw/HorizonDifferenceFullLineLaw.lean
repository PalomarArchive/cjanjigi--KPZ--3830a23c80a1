-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import KPZHorizon.Frozen.DifferenceLaw.IsDifferenceTailIntegral
public import KPZHorizon.Frozen.DifferenceLaw.DifferenceDrift
public import KPZHorizon.Frozen.DifferenceLaw.HorizonDifference
public import KPZHorizon.Frozen.DifferenceLaw.DifferenceLogRatio
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import KPZHorizon.Provider.DifferenceLaw.HorizonDifferenceFullLineLaw

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues
open scoped NNReal

universe u

namespace KPZHorizon

theorem horizon_difference_full_line_law (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P)
    (lam : OrderedDrifts 2) {Ω : Type u} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B Q) :
    ∃ A : Ω → PositiveTailIntegralPath,
      AEMeasurable A Q ∧
      (∀ᵐ ω ∂Q, is_difference_tail_integral β (differenceDrift lam) (B ω) (A ω)) ∧
      IdentDistrib (horizonDifference lam) (fun ω => differenceLogRatio β (A ω)) P Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.horizon_difference_full_line_law_provider β P hP lam Q B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END

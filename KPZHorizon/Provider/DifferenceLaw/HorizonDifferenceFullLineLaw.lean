module

public import KPZHorizon.DifferenceLaw

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues
open scoped NNReal

universe u

namespace KPZHorizon

/-- H `thm:lambda-F`: the full spatial difference has the guarded Brownian
tail-integral ratio law. -/
theorem horizon_difference_full_line_law_provider (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P)
    (lam : OrderedDrifts 2) {Ω : Type u} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B Q) :
    ∃ A : Ω → PositiveTailIntegralPath,
      AEMeasurable A Q ∧
      (∀ᵐ ω ∂Q, is_difference_tail_integral β (differenceDrift lam) (B ω) (A ω)) ∧
      IdentDistrib (horizonDifference lam) (fun ω => differenceLogRatio β (A ω)) P Q := by
  exact DifferenceLaw.full_line_law β P hP lam Q B hB

end KPZHorizon

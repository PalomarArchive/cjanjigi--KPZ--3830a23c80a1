module

public import KPZHorizon.DifferenceLaw

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues
open scoped NNReal

universe u

namespace KPZHorizon

/-- H `thm:lambda-F`: the nonnegative spatial difference has a Gamma factor
independent of the entire Brownian compact-integral path. -/
theorem horizon_difference_half_line_law_provider (β : PositiveTemperature)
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
        (fun ω => differenceGammaProfile β (X ω) (Y ω)) P Q := by
  exact DifferenceLaw.half_line_law β P hP lam Q B hB

end KPZHorizon

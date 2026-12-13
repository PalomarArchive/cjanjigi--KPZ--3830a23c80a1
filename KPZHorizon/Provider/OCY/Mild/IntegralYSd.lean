module

public import KPZHorizon.OCY.MildInduction

@[expose] public section

open PathLaws.Polymer.SemiDiscrete
open MeasureTheory ProbabilityTheory PathLaws
open PathLaws.StochasticIntegral
open scoped NNReal

namespace KPZHorizon

/-- The first moment in H, Ygamexp. -/
theorem integral_ySd_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints) :
    Integrable (fun ω => ySd (fun r => B r ω) γ mn xy) P ∧
    (∫ ω, ySd (fun r => B r ω) γ mn xy ∂P) =
      PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) := by
  exact integral_ySd_impl P B hBmeas hB hindep γ mn xy

end KPZHorizon

end

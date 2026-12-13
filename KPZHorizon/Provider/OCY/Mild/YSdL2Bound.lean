module

public import KPZHorizon.OCY.Mild

@[expose] public section

open PathLaws.Polymer.SemiDiscrete
open MeasureTheory ProbabilityTheory PathLaws

namespace KPZHorizon

/-- The local Gaussian and Minkowski estimate for H, Lemma Yrep, KH-E37. -/
theorem ySd_l2_bound_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints) :
    MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P ∧
    Integrable (fun ω => ySd (fun r => B r ω) γ mn xy ^ 2) P ∧
    Real.sqrt (∫ ω, ySd (fun r => B r ω) γ mn xy ^ 2 ∂P) ≤
      Real.exp (γ.1 ^ 2 * (xy.1.2 - xy.1.1) / 2) *
        PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) := by
  exact ySd_l2_bound_impl P B hBmeas hB hindep γ mn xy

end KPZHorizon

end

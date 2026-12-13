module

public import PathLaws.Polymer.StationaryOCY.BurkeFull.ExponentialFunctionalGamma
public import PathLaws.Polymer.StationaryOneLevel.BrownianModelLaw
public import PathLaws.KH.Provider.StationaryOCYBurke.GammaLawZhangOfFull

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.reciprocal_exponential_functional_gamma_of_full`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/ReciprocalExponentialFunctionalGammaOfFull.lean`. Source: Brownian scaling of the Z Gamma law gives H, `lem:int_Gamma`, with shape lambda/beta and rate beta^(-2). Finiteness and positivity are proved, not hypotheses. This uses the approved graph without changing its formula. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- Brownian scaling of the Z Gamma law gives H, `lem:int_Gamma`, with shape lambda/beta and rate beta^(-2). Finiteness and positivity are proved, not hypotheses. This uses the approved graph without changing its formula. -/
theorem reciprocal_exponential_functional_gamma_of_full_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B P)
    (β : Queues.PositiveTemperature) (lam : ℝ) (hlam : 0 < lam) :
    ∃ X : Ω → ℝ,
      (∀ᵐ ω ∂P, Queues.is_reciprocal_exponential_functional β lam (B ω) (X ω)) ∧
      HasLaw X (gammaMeasure (lam * β.val⁻¹) (β.val ^ 2)⁻¹) P := by
  exact reciprocal_exponential_functional_gamma_of_full_of_deps
    StationaryOneLevel.brownian_model_law gamma_law_zhang_of_full_provider
    P B hB β lam hlam

end PathLaws.StationaryOCY

end

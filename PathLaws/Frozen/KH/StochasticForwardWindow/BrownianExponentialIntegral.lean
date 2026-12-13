-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ItoDefinitions
public import PathLaws.Frozen.KH.StochasticForwardWindow.BrownianExponential
import PathLaws.KH.Provider.StochasticForwardWindow.BrownianExponentialIntegral

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws.StochasticIntegral

theorem brownianExponential_integral
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (i : ι) (c γ : ℝ) :
    (∀ u : Set.Iic T,
      Integrable (fun ω => (brownianExponential B i c γ u ω) ^ 2) P ∧
      (∫ ω, (brownianExponential B i c γ u ω) ^ 2 ∂P) =
        Real.exp ((2 * c + 2 * γ ^ 2) * (u.1 : ℝ))) ∧
    ∃ (f : elementaryIntegralDomain ℱ T P) (I : Set.Iic T → Ω → ℝ),
      (∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
        f.1 z = brownianExponential B i c γ ⟨z.1, hz⟩ z.2) ∧
      IsContinuousBrownianIntegral hB i f I ∧
      IsLocalBrownianIntegral hB i (brownianExponential B i c γ) I ∧
      ∀ᵐ ω ∂P,
        Integrable (fun v => brownianExponential B i c γ v ω)
          (occupationTimeMeasure T) ∧
        ∀ s u : Set.Iic T, s ≤ u →
          Integrable (fun v => brownianExponential B i c γ v ω)
            ((occupationTimeMeasure T).restrict (Set.Ioc s u)) ∧
          brownianExponential B i c γ u ω - brownianExponential B i c γ s ω =
            (c + γ ^ 2 / 2) *
              (∫ v in Set.Ioc s u, brownianExponential B i c γ v ω
                ∂occupationTimeMeasure T) + γ * (I u ω - I s ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StochasticIntegral.brownianExponential_integral_provider hB i c γ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StochasticIntegral

end
-- FROZEN_ANCHOR_SUFFIX_END

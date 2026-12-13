module

public import PathLaws.StochasticIntegral.ForwardWindow

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws.StochasticIntegral

/-- The Brownian exponential has the stated Gaussian second moment and a
continuous L² Itô integral satisfying the exponential equation at every pair
of ordered endpoints; H, Lemma Yrep and equation Ydif. -/
theorem brownianExponential_integral_provider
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
  ⟨fun u => brownianExponential_second_moment hB i c γ u,
    exponential_integral hB i c γ⟩

end PathLaws.StochasticIntegral

end

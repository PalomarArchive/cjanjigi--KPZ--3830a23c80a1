-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Stopped

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem stoppedIntervalIntegrand_mem_and_approx_of_continuous_adapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (H : ℝ≥0 → Ω → ℝ)
    (hHregular : IsContinuousAdaptedOn ℱ T P H)
    (hH : MemLp (fun z : ℝ≥0 × Ω => H z.1 z.2) 2
      (timeProbabilityMeasure T P))
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).1 : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).1 : WithTop ℝ≥0))) :
    MemLp (fun z => stoppedIntervalIntegrand H σ τ z.1 z.2) 2
        (timeProbabilityMeasure T P) ∧
      ∃ f : elementaryIntegralDomain ℱ T P,
        (∀ᵐ z ∂timeProbabilityMeasure T P,
          f.1 z = stoppedIntervalIntegrand H σ τ z.1 z.2) ∧
        ∃ (K : ℕ → PredictableElementary ℱ T P)
          (g : ℕ → Lp ℝ 2 (timeProbabilityMeasure T P)),
          (∀ n, ∀ᵐ z ∂timeProbabilityMeasure T P,
            g n z = (K n).process z.1 z.2) ∧
          Tendsto g atTop (𝓝 f.1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.stoppedIntervalIntegrand_mem_and_approx_of_continuous_adapted_provider H hHregular hH σ τ hσ hτ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END

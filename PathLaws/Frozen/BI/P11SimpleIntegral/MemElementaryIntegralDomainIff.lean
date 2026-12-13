-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.SimpleAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem mem_elementaryIntegralDomain_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Lp ℝ 2 (timeProbabilityMeasure T P)) :
    f ∈ elementaryIntegralDomain ℱ T P ↔
      ∃ (H : ℕ → PredictableElementary ℱ T P)
        (g : ℕ → Lp ℝ 2 (timeProbabilityMeasure T P)),
        (∀ n, ∀ᵐ z ∂timeProbabilityMeasure T P,
          g n z = (H n).process z.1 z.2) ∧
        Tendsto g atTop (𝓝 f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.mem_elementaryIntegralDomain_iff_provider f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END

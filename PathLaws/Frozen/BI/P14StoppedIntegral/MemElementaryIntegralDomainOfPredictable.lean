-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Stopped

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem mem_elementaryIntegralDomain_of_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (H : ℝ≥0 → Ω → ℝ)
    (hHpredictable : IsStronglyPredictable ℱ H)
    (hH : MemLp (fun z : ℝ≥0 × Ω => H z.1 z.2) 2
      (timeProbabilityMeasure T P)) :
    hH.toLp (fun z : ℝ≥0 × Ω => H z.1 z.2) ∈
      elementaryIntegralDomain ℱ T P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.mem_elementaryIntegralDomain_of_predictable_provider H hHpredictable hH
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END

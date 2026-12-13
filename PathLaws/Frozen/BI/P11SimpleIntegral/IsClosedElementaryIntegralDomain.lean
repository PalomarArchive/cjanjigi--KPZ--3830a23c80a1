-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.SimpleAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem isClosed_elementaryIntegralDomain
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} :
    IsClosed (elementaryIntegralDomain ℱ T P :
      Set (Lp ℝ 2 (timeProbabilityMeasure T P))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.isClosed_elementaryIntegralDomain_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END

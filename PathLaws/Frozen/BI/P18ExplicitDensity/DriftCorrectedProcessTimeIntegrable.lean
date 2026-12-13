-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ExplicitDensity

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem driftCorrectedProcess_time_integrable
    {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ≥0} (U : Ω → C(Iic T, E)) (u : Iic T) (ω : Ω) :
    Integrable (fun v : Iic T => U ω v)
      ((occupationTimeMeasure T).restrict {v | v ≤ u}) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.driftCorrectedProcess_time_integrable_provider U u ω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END

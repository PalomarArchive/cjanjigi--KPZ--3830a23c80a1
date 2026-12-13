-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledOccupationAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem measurable_killedPotentialOccupation
    (V : ℝ → ℝ≥0) (hV : Measurable V) (a : ℝ≥0) :
    Measurable (killedPotentialOccupation V a) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.measurable_killedPotentialOccupation_provider V hV a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END

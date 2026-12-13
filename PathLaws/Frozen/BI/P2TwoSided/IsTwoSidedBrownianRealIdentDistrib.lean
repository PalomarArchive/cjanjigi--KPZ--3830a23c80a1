-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem IsTwoSidedBrownianReal.identDistrib {Ω : Type*} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {B : Ω → C(ℝ, ℝ)} {B' : Ω' → C(ℝ, ℝ)}
    (hB : IsTwoSidedBrownianReal B P)
    (hB' : IsTwoSidedBrownianReal B' Q) :
    IdentDistrib B B' P Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsTwoSidedBrownianReal.identDistrib_provider hB hB'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END

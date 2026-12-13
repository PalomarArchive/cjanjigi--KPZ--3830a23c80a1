-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.PinnedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem brownian_pinnedHeight_identDistrib
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1) :
    IdentDistrib (fun ω => pinnedHeight (U ω)) S.B P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.brownian_pinnedHeight_identDistrib_provider P S Z hZ s t hst U hU
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END

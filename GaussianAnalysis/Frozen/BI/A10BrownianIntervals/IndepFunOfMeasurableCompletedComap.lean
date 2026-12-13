-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.BrownianIntervals

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GaussianAnalysis

theorem indepFun_of_measurable_completed_comap {Ω : Type*} [MeasurableSpace Ω]
    {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    (P : Measure Ω) (Y : Ω → E) (X : Ω → F) (Z : Ω → G)
    (hYX : IndepFun Y X P)
    (hZ : Measurable[eventuallyMeasurableSpace
      (MeasurableSpace.comap Y inferInstance) (ae P)] Z) :
    IndepFun Z X P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.indepFun_of_measurable_completed_comap_provider P Y X Z hYX hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END

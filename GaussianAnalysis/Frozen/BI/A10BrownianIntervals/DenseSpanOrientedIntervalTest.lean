-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.BrownianIntervals

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GaussianAnalysis

theorem dense_span_orientedIntervalTest :
    Dense (Submodule.span ℝ (Set.range orientedIntervalTest) :
      Set (Lp ℝ 2 (volume : Measure ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.dense_span_orientedIntervalTest_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END

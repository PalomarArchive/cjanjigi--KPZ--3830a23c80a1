-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.BrownianIntervals

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GaussianAnalysis

theorem linearIsometry_eq_of_orientedIntervalTest_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T U : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] E)
    (h : ∀ y, T (orientedIntervalTest y) = U (orientedIntervalTest y)) :
    T = U :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.linearIsometry_eq_of_orientedIntervalTest_eq_provider T U h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END

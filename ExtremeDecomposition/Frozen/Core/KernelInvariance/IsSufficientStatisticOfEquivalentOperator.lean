-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatistic
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.AreMEquivalentOperators
import ExtremeDecomposition.Provider.Core.KernelInvariance.IsSufficientStatisticOfEquivalentOperator

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem IsSufficientStatistic.of_equivalentOperator {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (Q Q' : @MarkovKernel Ω m)
    (h : @IsSufficientStatistic Ω m M Q) (heq : @AreMEquivalentOperators Ω m M Q Q') :
    @IsSufficientStatistic Ω m M Q' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.IsSufficientStatistic.of_equivalentOperator_provider M Q Q' h heq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

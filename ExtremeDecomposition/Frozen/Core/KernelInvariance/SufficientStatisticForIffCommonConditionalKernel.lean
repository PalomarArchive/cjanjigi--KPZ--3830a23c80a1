-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsCommonConditionalKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatisticFor
import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem sufficientStatisticFor_iff_commonConditionalKernel {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m) :
    @IsSufficientStatisticFor Ω m M m₀ Q ↔ @IsCommonConditionalKernel Ω m M m₀ Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.sufficientStatisticFor_iff_commonConditionalKernel_provider (m := m) M m₀ Q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

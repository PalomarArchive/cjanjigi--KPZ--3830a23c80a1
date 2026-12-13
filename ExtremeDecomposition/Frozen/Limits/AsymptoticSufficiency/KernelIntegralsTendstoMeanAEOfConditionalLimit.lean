-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatisticFor
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.TendstoKernelMAE
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.HasConditionalKernelLimit
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.KernelIntegralsTendstoMeanAE
import ExtremeDecomposition.Provider.Limits.AsymptoticSufficiency.KernelIntegralsTendstoMeanAEOfConditionalLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem kernelIntegralsTendstoMeanAE_of_conditional_limit {Ω : Type*}
    [m : MeasurableSpace Ω] (M : Set (@ProbabilityMeasure Ω m))
    (m₀ : MeasurableSpace Ω) (Qn : ℕ → @MarkovKernel Ω m) (Q : @MarkovKernel Ω m)
    (hQ : @IsSufficientStatisticFor Ω m M m₀ Q) (hrows : @HasRowsInClass Ω m M Q)
    (hQn : @TendstoKernelMAE Ω m M Qn Q)
    (P : @ProbabilityMeasure Ω m) (hP : P ∈ @extremePoints Ω m M)
    (f : Ω → ℝ)
    (hlim : @HasConditionalKernelLimit Ω m ({P} : Set (@ProbabilityMeasure Ω m)) m₀ Qn f) :
    @KernelIntegralsTendstoMeanAE Ω m Qn P f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.kernelIntegralsTendstoMeanAE_of_conditional_limit_provider (m := m) M m₀ Qn Q hQ hrows hQn P hP f hlim
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSufficient
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.IsAsymptoticallySufficient
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.HasConditionalKernelLimit
import ExtremeDecomposition.Provider.Limits.AsymptoticSufficiency.AsymptoticallySufficientOfConditionalLimits

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem asymptoticallySufficient_of_conditional_limits {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω)
    (Qn : ℕ → @MarkovKernel Ω m) (hΩ : @IsBSpace Ω m) (hm₀ : m₀ ≤ m)
    (hlim : ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
      @HasConditionalKernelLimit Ω m M m₀ Qn f) :
    @IsAsymptoticallySufficient Ω m M Qn ∧ @IsSufficient Ω m M m₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.asymptoticallySufficient_of_conditional_limits_provider (m := m) M m₀ Qn hΩ hm₀ hlim
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

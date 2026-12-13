-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsHSufficientStatistic
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.HasAveragingProperty
public import ExtremeDecomposition.Frozen.Core.Held.HasCommonFullSetOfRowsInClass
import ExtremeDecomposition.Provider.Core.Held.ExistsAveragingHsufficientStatistic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem exists_averaging_hsufficient_statistic {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (hconv : @IsConvexClass Ω m M)
    (hsep : @IsSeparableClass Ω m M) (hne : M.Nonempty)
    (hstat : ∃ Q : @MarkovKernel Ω m, @IsHSufficientStatistic Ω m M Q ∧
      @HasCommonFullSetOfRowsInClass Ω m M Q) :
    ∃ Q : @MarkovKernel Ω m, @IsHSufficientStatistic Ω m M Q ∧ @HasAveragingProperty Ω m Q ∧
      M = @invariantMeasures Ω m Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.exists_averaging_hsufficient_statistic_provider M hconv hsep hne hstat
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

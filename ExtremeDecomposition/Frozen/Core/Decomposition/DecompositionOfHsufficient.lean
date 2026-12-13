-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsSimplex
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionOfHsufficient

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

theorem decomposition_of_hsufficient {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω)
    (hsep : @IsSeparableClass Ω m M) (hsuff : @IsHSufficient Ω m M m₀) :
    MeasurableSet {P : M | P.val ∈ @extremePoints Ω m M} ∧
      (∀ P : M, ∃! μ : ProbabilityMeasure M,
        @IsBarycentre Ω m M μ P.val ∧ IsConcentratedOn μ {R : M | R.val ∈ @extremePoints Ω m M}) ∧
      (@IsConvexClass Ω m M → @IsSimplex Ω m M) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.decomposition_of_hsufficient_provider (m := m) M m₀ hsep hsuff
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

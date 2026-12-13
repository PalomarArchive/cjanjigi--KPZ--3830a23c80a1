-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsQInvariant
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.PreservesConditionalExpectations
import ExtremeDecomposition.Provider.Core.KernelInvariance.InvariantFieldPreservesConditionalExpectations

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem invariantField_preservesConditionalExpectations {Ω : Type*}
    [m : MeasurableSpace Ω] (Q : @MarkovKernel Ω m) (m₀ : MeasurableSpace Ω)
    (hm₀ : m₀ ≤ m) (hinv : ∀ A : Set Ω, MeasurableSet[m₀] A → @IsQInvariant Ω m Q A)
    (P : @ProbabilityMeasure Ω m) (hP : @IsInvariantMeasure Ω m Q P) :
    @PreservesConditionalExpectations Ω m m₀ P Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.invariantField_preservesConditionalExpectations_provider (m := m) Q m₀ hm₀ hinv P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

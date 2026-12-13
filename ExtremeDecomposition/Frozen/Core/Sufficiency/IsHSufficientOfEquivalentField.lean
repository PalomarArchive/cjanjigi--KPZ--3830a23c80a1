-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.AreMEquivalentFields
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
import ExtremeDecomposition.Provider.Core.Sufficiency.IsHSufficientOfEquivalentField

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem IsHSufficient.of_equivalentField {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ m₁ : MeasurableSpace Ω)
    (h : @IsHSufficient Ω m M m₀) (heq : @AreMEquivalentFields Ω m M m₀ m₁) :
    @IsHSufficient Ω m M m₁ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.IsHSufficient.of_equivalentField_provider (m := m) M m₀ m₁ h heq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

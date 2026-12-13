-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.AreMEquivalentFields
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsExtremeZeroOneField
import ExtremeDecomposition.Provider.Core.SufficientField.HsufficientIffEquivalentExtremeZeroOneField

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

theorem hsufficient_iff_equivalent_extremeZeroOneField {Ω : Type*}
    [m : MeasurableSpace Ω] (M : Set (@ProbabilityMeasure Ω m))
    (hsep : @IsSeparableClass Ω m M)
    (hex : ∃ m₀ : MeasurableSpace Ω, @IsHSufficient Ω m M m₀) :
    ∃ m₁ : MeasurableSpace Ω, @IsExtremeZeroOneField Ω m M m₁ ∧
      ∀ m₀ : MeasurableSpace Ω, m₀ ≤ m →
        (@IsHSufficient Ω m M m₀ ↔ @AreMEquivalentFields Ω m M m₀ m₁) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.hsufficient_iff_equivalent_extremeZeroOneField_provider M hsep hex
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

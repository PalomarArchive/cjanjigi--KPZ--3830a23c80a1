-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsExtremeZeroOneField
import ExtremeDecomposition.Provider.Core.SufficientField.ExistsUniqueExtremeZeroOneField

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

theorem existsUnique_extremeZeroOneField {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) :
    ∃! m₁ : MeasurableSpace Ω, @IsExtremeZeroOneField Ω m M m₁ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.existsUnique_extremeZeroOneField_provider M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

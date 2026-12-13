-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsSimplex
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsExtremeZeroOneField
import ExtremeDecomposition.Provider.Core.SufficientField.ExtremeZeroOneFieldConditionalProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

theorem extremeZeroOneField_conditionalProbability {Ω : Type*}
    [m : MeasurableSpace Ω] (M : Set (@ProbabilityMeasure Ω m)) (hsimplex : @IsSimplex Ω m M)
    (m₁ : MeasurableSpace Ω) (hfield : @IsExtremeZeroOneField Ω m M m₁)
    (P : @ProbabilityMeasure Ω m) (hP : @IsExtremePoint Ω m M P)
    (A : Set Ω) (hA : MeasurableSet[m] A) :
    Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) (P : @Measure Ω m) ∧
      (P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₁] =ᵐ[(P : @Measure Ω m)]
        fun _ => (P : @Measure Ω m).real A :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.extremeZeroOneField_conditionalProbability_provider (m := m) M hsimplex m₁ hfield P hP A hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

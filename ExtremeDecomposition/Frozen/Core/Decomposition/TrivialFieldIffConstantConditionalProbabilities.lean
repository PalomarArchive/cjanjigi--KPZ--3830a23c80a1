-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsTrivialOn
import ExtremeDecomposition.Provider.Core.Decomposition.TrivialFieldIffConstantConditionalProbabilities

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

theorem trivialField_iff_constant_conditionalProbabilities {Ω : Type*}
    [m : MeasurableSpace Ω] (P : @ProbabilityMeasure Ω m) (m₀ : MeasurableSpace Ω)
    (hm₀ : m₀ ≤ m) :
    (@IsTrivialOn Ω m P m₀ ↔
      ∀ Z : Ω → ℝ, @Measurable Ω ℝ m₀ inferInstance Z →
        ∃ c : ℝ, Z =ᵐ[(P : @Measure Ω m)] fun _ => c) ∧
    (@IsTrivialOn Ω m P m₀ ↔
      ∀ A : Set Ω, MeasurableSet[m] A →
        Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) (P : @Measure Ω m) ∧
          (P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] =ᵐ[(P : @Measure Ω m)]
            fun _ => (P : @Measure Ω m).real A) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.trivialField_iff_constant_conditionalProbabilities_provider (m := m) P m₀ hm₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

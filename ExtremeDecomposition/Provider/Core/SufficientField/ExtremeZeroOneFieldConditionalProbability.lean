module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsSimplex
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsExtremeZeroOneField
public import ExtremeDecomposition.Provider.Core.Decomposition.TrivialFieldIffConstantConditionalProbabilities

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

/-- Dynkin (3.15): under an extreme law, conditioning an event on the field
of (3.14) gives its constant probability. -/
theorem extremeZeroOneField_conditionalProbability_provider {Ω : Type*}
    [m : MeasurableSpace Ω] (M : Set (@ProbabilityMeasure Ω m)) (hsimplex : @IsSimplex Ω m M)
    (m₁ : MeasurableSpace Ω) (hfield : @IsExtremeZeroOneField Ω m M m₁)
    (P : @ProbabilityMeasure Ω m) (hP : @IsExtremePoint Ω m M P)
    (A : Set Ω) (hA : MeasurableSet[m] A) :
    Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) (P : @Measure Ω m) ∧
      (P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₁] =ᵐ[(P : @Measure Ω m)]
        fun _ => (P : @Measure Ω m).real A := by
  have _hsimplex := hsimplex
  -- Definition (3.14) makes this a subfield of the ambient field.
  have hsub : m₁ ≤ m := fun B hB => ((hfield B).mp hB).1
  -- Every extreme law is trivial on this field by the same definition.
  have htrivial : @IsTrivialOn Ω m P m₁ :=
    ⟨hsub, fun B hB => ((hfield B).mp hB).2 P hP⟩
  -- Apply the indicator clause of Theorem 3.1, step 1°.
  exact (@trivialField_iff_constant_conditionalProbabilities_provider Ω m P m₁ hsub).2.mp
    htrivial A hA

end ExtremeDecomposition

end

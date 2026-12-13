module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Provider.Core.Sufficiency.IsSufficientOfEquivalentField

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §3.1: H-sufficiency is preserved under equivalence of fields. -/
theorem IsHSufficient.of_equivalentField_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ m₁ : MeasurableSpace Ω)
    (h : @IsHSufficient Ω m M m₀) (heq : @AreMEquivalentFields Ω m M m₀ m₁) :
    @IsHSufficient Ω m M m₁ := by
  obtain ⟨Q, hQ, hrows⟩ := h
  -- Transfer the common conditional kernel without changing its rows.
  have hQ₁ := @commonConditionalKernel_of_equivalentField Ω m M m₀ m₁ Q hQ heq
  exact ⟨Q, hQ₁, hrows⟩

end ExtremeDecomposition

end

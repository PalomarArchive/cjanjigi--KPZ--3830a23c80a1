module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSufficient
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.SufficientField.FamilyInvariantMeasures
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel
public import ExtremeDecomposition.Proofs.ConditionalInvariantRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.4: sufficiency for a countable invariant family implies
H-sufficiency when conditional expectations are preserved. -/
theorem hsufficient_of_countable_invariant_family_provider {Ω T : Type*}
    [m : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] [Countable T]
    (V : T → (@MarkovKernel Ω m)) (m₀ : MeasurableSpace Ω)
    (hsuff : @IsSufficient Ω m (@familyInvariantMeasures Ω _ m V) m₀)
    (hcond : ∀ P ∈ @familyInvariantMeasures Ω _ m V, ∀ t : T,
      @PreservesConditionalExpectations Ω m m₀ P (V t)) :
    @IsHSufficient Ω m (@familyInvariantMeasures Ω _ m V) m₀ := by
  let : MeasurableSpace Ω := m
  obtain ⟨Q, hQ⟩ := hsuff
  -- Equation (3.20) identifies the supplied conditional kernel as a statistic.
  have hstat : IsSufficientStatisticFor (familyInvariantMeasures V) m₀ Q :=
    (sufficientStatisticFor_iff_commonConditionalKernel_provider _ _ _).2 hQ
  refine ⟨Q, hQ, ?_⟩
  intro P hP
  -- Equation (3.23) holds for each operator; intersect the countable events.
  have hrows : ∀ t : T, ∀ᵐ ω ∂(P : Measure Ω),
      IsInvariantMeasure (V t) (kernelRow Q ω) :=
    fun t => ae_invariant_rows_of_preservesConditionalExpectations _ _ _ _ hstat P hP
      (hcond P hP t)
  exact ae_all_iff.2 hrows

end ExtremeDecomposition

end

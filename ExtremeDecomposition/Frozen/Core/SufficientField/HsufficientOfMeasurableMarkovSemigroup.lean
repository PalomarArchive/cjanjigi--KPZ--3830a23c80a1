-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSufficient
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.PreservesConditionalExpectations
public import ExtremeDecomposition.Frozen.Core.SufficientField.FamilyInvariantMeasures
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
import ExtremeDecomposition.Provider.Core.SufficientField.HsufficientOfMeasurableMarkovSemigroup

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

theorem hsufficient_of_measurable_markov_semigroup {Ω : Type*}
    [m : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (V : ℝ≥0 → (@MarkovKernel Ω m)) (hV : @IsMeasurableMarkovSemigroup Ω m V)
    (m₀ : MeasurableSpace Ω)
    (hsuff : @IsSufficient Ω m (@familyInvariantMeasures Ω _ m V) m₀)
    (hcond : ∀ P ∈ @familyInvariantMeasures Ω _ m V, ∀ t : ℝ≥0,
      @PreservesConditionalExpectations Ω m m₀ P (V t)) :
    @IsHSufficient Ω m (@familyInvariantMeasures Ω _ m V) m₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.hsufficient_of_measurable_markov_semigroup_provider (m := m) V hV m₀ hsuff hcond
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

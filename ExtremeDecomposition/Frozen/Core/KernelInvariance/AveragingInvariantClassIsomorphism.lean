-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexMeasurableIsomorphism
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsCommonConditionalKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnMeasureFrom
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.HasAveragingProperty
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantField
import ExtremeDecomposition.Provider.Core.KernelInvariance.AveragingInvariantClassIsomorphism

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem averaging_invariant_class_isomorphism {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) (havg : @HasAveragingProperty Ω m Q) :
    (∃! m₀ : MeasurableSpace Ω, @IsInvariantField Ω m Q m₀) ∧
    ∃ m₀ : MeasurableSpace Ω, @IsInvariantField Ω m Q m₀ ∧
      @IsCommonConditionalKernel Ω m (@invariantMeasures Ω m Q) m₀ Q ∧
      @HasRowsInClass Ω m (@invariantMeasures Ω m Q) Q ∧
      ∃ T : (@invariantMeasures Ω m Q) ≃
          (Set.univ : Set (@ProbabilityMeasure Ω m₀)),
        @IsConvexMeasurableIsomorphism Ω Ω m m₀
          (@invariantMeasures Ω m Q) Set.univ T ∧
        (∀ P : @invariantMeasures Ω m Q, ∀ A : Set Ω, MeasurableSet[m₀] A →
          (T P).val.val A = (P.val : @Measure Ω m) A) ∧
        ∀ P₀ : (Set.univ : Set (@ProbabilityMeasure Ω m₀)),
          @KernelActsOnMeasureFrom Ω m m₀ Q P₀.val (T.symm P₀).val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.averaging_invariant_class_isomorphism_provider Q havg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

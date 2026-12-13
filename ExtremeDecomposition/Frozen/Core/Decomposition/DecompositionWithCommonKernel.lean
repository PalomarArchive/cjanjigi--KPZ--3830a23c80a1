-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.KernelRow
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsCommonConditionalKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import ExtremeDecomposition.Frozen.Core.Decomposition.IsKernelLaw
import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionWithCommonKernel

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

theorem decomposition_with_common_kernel {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (hsep : @IsSeparableClass Ω m M) (hcond : @IsCommonConditionalKernel Ω m M m₀ Q)
    (hrows : @HasRowsInClass Ω m M Q) :
    MeasurableSet {P : M | P.val ∈ @extremePoints Ω m M} ∧
      (@extremePoints Ω m M ⊆ Set.range (@kernelRow Ω m Q)) ∧
      (∀ P : M, ∃ μ : ProbabilityMeasure M,
        @IsBarycentre Ω m M μ P.val ∧
        IsConcentratedOn μ {R : M | R.val ∈ @extremePoints Ω m M} ∧
        @IsKernelLaw Ω m M Q P.val μ ∧
        ∀ ν : ProbabilityMeasure M,
          @IsBarycentre Ω m M ν P.val →
          IsConcentratedOn ν {R : M | R.val ∈ @extremePoints Ω m M} → ν = μ) ∧
      (∀ P ∈ M, @IsExtremePoint Ω m M P ↔
        ∀ᵐ ω ∂(P : @Measure Ω m), @kernelRow Ω m Q ω = P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.decomposition_with_common_kernel_provider (m := m) M m₀ Q hsep hcond hrows
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

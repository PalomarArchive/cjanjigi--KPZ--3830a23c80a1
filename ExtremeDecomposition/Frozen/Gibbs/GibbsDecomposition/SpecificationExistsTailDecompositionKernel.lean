-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsCommonConditionalKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import ExtremeDecomposition.Frozen.Core.Decomposition.IsKernelLaw
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationTailField
import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationExistsTailDecompositionKernel

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

theorem Specification.exists_tail_decomposition_kernel {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    ∃ Q : MarkovKernel Ω,
      IsCommonConditionalKernel spec.gibbsStates spec.tailField Q ∧
      HasRowsInClass spec.gibbsStates Q ∧
      (∀ P ∈ spec.gibbsStates,
        ∀ᵐ ω ∂(P : Measure Ω), kernelRow Q ω ∈ extremePoints spec.gibbsStates) ∧
      ∀ P : spec.gibbsStates, ∃ μ : ProbabilityMeasure spec.gibbsStates,
        IsBarycentre spec.gibbsStates μ P.val ∧
        IsConcentratedOn μ {R : spec.gibbsStates | R.val ∈ extremePoints spec.gibbsStates} ∧
        IsKernelLaw spec.gibbsStates Q P.val μ ∧
        ∀ ν : ProbabilityMeasure spec.gibbsStates,
          IsBarycentre spec.gibbsStates ν P.val →
          IsConcentratedOn ν {R : spec.gibbsStates | R.val ∈ extremePoints spec.gibbsStates} →
          ν = μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.Specification.exists_tail_decomposition_kernel_provider spec hΩ hcountablyCofinal
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

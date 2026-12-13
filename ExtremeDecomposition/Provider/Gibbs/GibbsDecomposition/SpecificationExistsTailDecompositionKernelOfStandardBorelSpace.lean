module

public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationExistsTailDecompositionKernel
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- On a standard Borel space, the tail kernel gives the extreme decomposition of Gibbs
states, as in Dynkin Theorems 5.1 and 3.1, (3.1)–(3.3). -/
theorem Specification.exists_tail_decomposition_kernel_of_standardBorelSpace_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (spec : Specification L Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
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
          ν = μ := by
  -- Standard Borel spaces are B-spaces (§4.2).
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply Theorems 5.1 and 3.1 with their common kernel and representation witnesses.
  exact spec.exists_tail_decomposition_kernel_provider hΩ hcountablyCofinal

end ExtremeDecomposition

end

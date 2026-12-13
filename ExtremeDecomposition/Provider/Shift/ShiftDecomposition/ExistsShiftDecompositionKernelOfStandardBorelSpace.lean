module

public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace
public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.ExistsShiftDecompositionKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1, (3.3)–(3.4), applied to Lemma 6.1: a standard Borel
space admits a shift decomposition using the same limiting kernel. -/
theorem exists_shift_decomposition_kernel_of_standardBorelSpace_provider {Ω : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : Ω → Ω) (hT : Measurable T) :
    ∃ Q : MarkovKernel Ω,
      IsCommonConditionalKernel (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) Q ∧
      HasRowsInClass (invariantMeasures (shiftKernel T hT)) Q ∧
      TendstoKernelMAE (invariantMeasures (shiftKernel T hT)) (shiftCesaroKernels T hT) Q ∧
      ∀ P : invariantMeasures (shiftKernel T hT),
        ∃ μ : ProbabilityMeasure (invariantMeasures (shiftKernel T hT)),
          IsBarycentre (invariantMeasures (shiftKernel T hT)) μ P.val ∧
          IsConcentratedOn μ
            {R : invariantMeasures (shiftKernel T hT) |
              R.val ∈ extremePoints (invariantMeasures (shiftKernel T hT))} ∧
          IsKernelLaw (invariantMeasures (shiftKernel T hT)) Q P.val μ ∧
          ∀ ν : ProbabilityMeasure (invariantMeasures (shiftKernel T hT)),
            IsBarycentre (invariantMeasures (shiftKernel T hT)) ν P.val →
            IsConcentratedOn ν
              {R : invariantMeasures (shiftKernel T hT) |
                R.val ∈ extremePoints (invariantMeasures (shiftKernel T hT))} →
            ν = μ :=
by
  -- The standard Borel space has a support system as in §4.2.
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply Theorem 3.1 to the common kernel from Lemma 6.1.
  exact exists_shift_decomposition_kernel_provider hΩ T hT

end ExtremeDecomposition

end

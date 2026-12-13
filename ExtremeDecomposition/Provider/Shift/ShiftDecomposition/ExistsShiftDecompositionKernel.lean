module

public import ExtremeDecomposition.Provider.Shift.Shift.ExistsShiftCesaroHsufficientLimit
public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionWithCommonKernel
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceIsSeparableClass

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1, (3.3), applied to Lemma 6.1: the Cesàro limit kernel
provides the unique representation of each invariant law on the extreme laws. -/
theorem exists_shift_decomposition_kernel_provider {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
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
  -- Lemma 6.1 supplies one kernel with conditional, row, and Cesàro limit properties.
  obtain ⟨Q, _hstat, hcond, hrows, hlim⟩ :=
    exists_shift_cesaro_hsufficient_limit_provider hΩ T hT
  -- The B-space separator also separates the subclass of invariant laws.
  have hsep : IsSeparableClass (invariantMeasures (shiftKernel T hT)) := by
    obtain ⟨𝒜, hcount, hmeas, hseparate⟩ := hΩ.isSeparableClass_provider
    exact ⟨𝒜, hcount, hmeas, fun P _ R _ h =>
      hseparate P (mem_univ P) R (mem_univ R) h⟩
  -- Theorem 3.1 gives (3.3) and uniqueness for this same limiting kernel.
  have hdecomp := decomposition_with_common_kernel_provider
    (invariantMeasures (shiftKernel T hT)) (MeasurableSpace.invariants T)
    Q hsep hcond hrows
  exact ⟨Q, hcond, hrows, hlim, hdecomp.2.2.1⟩

end ExtremeDecomposition

end

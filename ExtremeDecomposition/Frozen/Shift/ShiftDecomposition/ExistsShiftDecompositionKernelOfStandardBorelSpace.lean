-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsCommonConditionalKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Core.Decomposition.IsKernelLaw
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.TendstoKernelMAE
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftCesaroKernels
import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.ExistsShiftDecompositionKernelOfStandardBorelSpace

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem exists_shift_decomposition_kernel_of_standardBorelSpace {Ω : Type*}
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
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.exists_shift_decomposition_kernel_of_standardBorelSpace_provider T hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

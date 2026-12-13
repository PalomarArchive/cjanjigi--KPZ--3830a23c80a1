-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsCommonConditionalKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatisticFor
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.TendstoKernelMAE
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftCesaroKernels
import ExtremeDecomposition.Provider.Shift.Shift.ExistsShiftCesaroHsufficientLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem exists_shift_cesaro_hsufficient_limit {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    ∃ Q : MarkovKernel Ω,
      IsSufficientStatisticFor (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) Q ∧
      IsCommonConditionalKernel (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) Q ∧
      HasRowsInClass (invariantMeasures (shiftKernel T hT)) Q ∧
      TendstoKernelMAE (invariantMeasures (shiftKernel T hT)) (shiftCesaroKernels T hT) Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.exists_shift_cesaro_hsufficient_limit_provider hΩ T hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

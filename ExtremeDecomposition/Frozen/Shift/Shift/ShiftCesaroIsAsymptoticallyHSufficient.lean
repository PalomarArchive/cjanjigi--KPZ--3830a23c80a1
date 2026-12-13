-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.IsAsymptoticallyHSufficient
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftCesaroKernels
import ExtremeDecomposition.Provider.Shift.Shift.ShiftCesaroIsAsymptoticallyHSufficient

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem shift_cesaro_isAsymptoticallyHSufficient {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    IsAsymptoticallyHSufficient (invariantMeasures (shiftKernel T hT))
      (shiftCesaroKernels T hT) ∧
      IsHSufficient (invariantMeasures (shiftKernel T hT)) (MeasurableSpace.invariants T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.shift_cesaro_isAsymptoticallyHSufficient_provider hΩ T hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

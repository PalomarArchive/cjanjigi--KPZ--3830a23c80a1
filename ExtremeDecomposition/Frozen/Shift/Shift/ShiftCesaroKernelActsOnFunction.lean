-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftCesaroKernel
import ExtremeDecomposition.Provider.Shift.Shift.ShiftCesaroKernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem shiftCesaroKernel_actsOnFunction {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) (n : ℕ+) (f : Ω → ℝ)
    (hf : IsBoundedMeasurable m f) :
    KernelActsOnFunction (shiftCesaroKernel T hT n) f
      (fun ω => (n.val : ℝ)⁻¹ * ∑ k ∈ Finset.range n.val, f ((T^[k]) ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.shiftCesaroKernel_actsOnFunction_provider T hT n f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

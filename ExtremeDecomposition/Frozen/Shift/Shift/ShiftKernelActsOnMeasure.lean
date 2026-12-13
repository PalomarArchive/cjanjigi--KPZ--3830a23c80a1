-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnMeasure
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
import ExtremeDecomposition.Provider.Shift.Shift.ShiftKernelActsOnMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem shiftKernel_actsOnMeasure {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) (P : ProbabilityMeasure Ω) :
    KernelActsOnMeasure (shiftKernel T hT) P (P.map T) ∧
      ∀ A : Set Ω, MeasurableSet A →
        (P.map T : Measure Ω) A = (P : Measure Ω) (T ⁻¹' A) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.shiftKernel_actsOnMeasure_provider T hT P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

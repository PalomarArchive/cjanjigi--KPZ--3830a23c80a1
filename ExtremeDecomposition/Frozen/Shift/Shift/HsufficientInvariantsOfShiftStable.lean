-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
import ExtremeDecomposition.Provider.Shift.Shift.HsufficientInvariantsOfShiftStable

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem hsufficient_invariants_of_shift_stable {Ω : Type*} [m : MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T)
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω)
    (hm₀ : m₀ ≤ m) (hM : @IsConvexClass Ω m M)
    (hTM : ∀ P ∈ M, @ProbabilityMeasure.map Ω Ω m m P T ∈ M)
    (hTm₀ : @Measurable Ω Ω m₀ m₀ T) (hsuff : @IsHSufficient Ω m M m₀) :
    @IsHSufficient Ω m (M ∩ @invariantMeasures Ω m (@shiftKernel Ω m T hT))
      (@MeasurableSpace.invariants Ω m₀ T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.hsufficient_invariants_of_shift_stable_provider (m := m) hΩ T hT M m₀ hm₀ hM hTM hTm₀ hsuff
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

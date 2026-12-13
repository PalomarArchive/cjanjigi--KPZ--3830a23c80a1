-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure
public import ExtremeDecomposition.Frozen.Spec.Specification.Specification
public import ExtremeDecomposition.Frozen.Spec.Specification.IsGibbsState
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
import ExtremeDecomposition.Provider.Spec.Specification.IsGibbsStateIffCofinalIsInvariantMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

theorem isGibbsState_iff_cofinal_isInvariantMeasure {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (Λn : ℕ → L) (hcofinal : IsCofinalSequence Λn) (P : ProbabilityMeasure Ω) :
    IsGibbsState spec P ↔ ∀ n : ℕ, IsInvariantMeasure (spec.kernel (Λn n)) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.isGibbsState_iff_cofinal_isInvariantMeasure_provider spec Λn hcofinal P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

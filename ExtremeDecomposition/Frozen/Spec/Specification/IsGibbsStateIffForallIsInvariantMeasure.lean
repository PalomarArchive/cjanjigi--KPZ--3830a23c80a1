-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure
public import ExtremeDecomposition.Frozen.Spec.Specification.Specification
public import ExtremeDecomposition.Frozen.Spec.Specification.IsGibbsState
import ExtremeDecomposition.Provider.Spec.Specification.IsGibbsStateIffForallIsInvariantMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

theorem isGibbsState_iff_forall_isInvariantMeasure {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (P : ProbabilityMeasure Ω) :
    IsGibbsState spec P ↔ ∀ Λ : L, IsInvariantMeasure (spec.kernel Λ) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.isGibbsState_iff_forall_isInvariantMeasure_provider spec P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

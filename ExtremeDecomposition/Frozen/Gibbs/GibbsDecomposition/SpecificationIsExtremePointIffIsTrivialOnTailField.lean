-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsTrivialOn
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationTailField
import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationIsExtremePointIffIsTrivialOnTailField

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

theorem Specification.isExtremePoint_iff_isTrivialOn_tailField {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (hP : IsGibbsState spec P) :
    IsExtremePoint spec.gibbsStates P ↔ IsTrivialOn P spec.tailField :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.Specification.isExtremePoint_iff_isTrivialOn_tailField_provider spec hΩ hcountablyCofinal P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

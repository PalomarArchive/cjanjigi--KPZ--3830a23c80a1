-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.IsAsymptoticallyHSufficient
public import ExtremeDecomposition.Frozen.Spec.Specification.Specification
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationTailField
import ExtremeDecomposition.Provider.Spec.Specification.SpecificationTailIsHSufficientAndAsymptoticallyHSufficient

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

theorem Specification.tail_isHSufficient_and_asymptoticallyHSufficient
    {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    IsHSufficient spec.gibbsStates spec.tailField ∧
      ∀ Λn : ℕ → L, Monotone Λn → IsCofinalSequence Λn →
        IsAsymptoticallyHSufficient spec.gibbsStates (fun n => spec.kernel (Λn n)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.Specification.tail_isHSufficient_and_asymptoticallyHSufficient_provider spec hΩ hcountablyCofinal
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

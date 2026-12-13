-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Spec.Specification.Specification
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationTailField
import ExtremeDecomposition.Provider.Spec.Specification.SpecificationTendstoCondExpTailField

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

theorem Specification.tendsto_condExp_tailField {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (Λn : ℕ → L) (hmonotone : Monotone Λn) (hcofinal : IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (f : Ω → ℝ) (hf : Integrable f (P : Measure Ω)) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n => (P : Measure Ω)[f | spec.field (Λn n)] ω) atTop
        (𝓝 ((P : Measure Ω)[f | spec.tailField] ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.Specification.tendsto_condExp_tailField_provider spec Λn hmonotone hcofinal P f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

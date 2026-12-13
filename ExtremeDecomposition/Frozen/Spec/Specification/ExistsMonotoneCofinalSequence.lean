-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Directed
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
import ExtremeDecomposition.Provider.Spec.Specification.ExistsMonotoneCofinalSequence

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

theorem exists_monotone_cofinalSequence {L : Type*} [Preorder L]
    (hdirected : IsDirected L (· ≤ ·)) (Λn : ℕ → L)
    (hcofinal : IsCofinalSequence Λn) :
    ∃ Γn : ℕ → L, Monotone Γn ∧ IsCofinalSequence Γn :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.exists_monotone_cofinalSequence_provider hdirected Λn hcofinal
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END

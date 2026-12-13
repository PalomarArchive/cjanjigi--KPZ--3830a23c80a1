-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.StateSpace.Slice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem initialProfile_ae_mem_cicmSlice {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (lam : ℝ) :
    ∀ᵐ ω ∂P, ∃ u : CicmSlice, cicmSliceInclusion u = initialProfile (S.B ω) lam :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialProfile_ae_mem_cicmSlice_provider P S lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END

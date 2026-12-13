-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem brownian_ae_linear_envelope {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) :
    ∀ᵐ ω ∂P, PathLaws.HasTwoSidedLinearEnvelope (fun _ : Unit => S.B ω) 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.brownian_ae_linear_envelope_provider P S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END

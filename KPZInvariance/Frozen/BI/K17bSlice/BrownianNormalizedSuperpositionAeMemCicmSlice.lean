-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.StateSpace.Slice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem brownian_normalized_superposition_ae_mem_cicmSlice
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∀ᵐ ω ∂P, ∃ V : ↥GreensCDRP.cicm,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst V.1 ∧
      ∃ u : CicmSlice,
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
          (cicmSliceInclusion u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.brownian_normalized_superposition_ae_mem_cicmSlice_provider P S Z hZ lam s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END

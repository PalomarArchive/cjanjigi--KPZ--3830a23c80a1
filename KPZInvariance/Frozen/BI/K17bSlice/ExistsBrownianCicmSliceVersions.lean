-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.StateSpace.Slice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

theorem exists_brownian_cicmSlice_versions {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ F U : Ω → CicmSlice, Measurable F ∧ Measurable U ∧
      ∀ᵐ ω ∂P,
        cicmSliceInclusion (F ω) = initialProfile (S.B ω) lam ∧
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
          (cicmSliceInclusion (U ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_brownian_cicmSlice_versions_provider P S Z hZ lam s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END

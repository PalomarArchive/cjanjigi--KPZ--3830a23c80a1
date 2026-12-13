-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Limits.LogPairing

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem exists_positive_brownianSuperposition_version
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (s : ℝ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) :
    ∃ U : Ω → PositiveProfile, Measurable U ∧
      ∀ᵐ ω ∂P, IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s (s + T)
        (lt_add_of_pos_right s hT) (U ω).1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_positive_brownianSuperposition_version_provider P S s T hT Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END

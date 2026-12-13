-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.Slope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem slopePairing_stein_identity
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1)
    (f : SpatialTestFunction) :
    (∀ ω, Integrable (fun x => deriv f.1 x * Real.log ((U ω).1 x))) ∧
    Integrable (fun q : ℝ × Ω => deriv f.1 q.1 * Real.log ((U q.2).1 q.1))
      ((volume : Measure ℝ).prod P) ∧
    Integrable (fun ω => slopePairing f (U ω)) P ∧
    GaussianAnalysis.satisfies_stein_identity
      (fun ω => slopePairing f (U ω)) 0
      ⟨‖spatialTestL2 f‖ ^ 2, sq_nonneg _⟩ P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.slopePairing_stein_identity_provider P S Z hZ s t hst U hU f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.Slope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem slopePairing_fin_family_gaussian
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1)
    (n : ℕ) (f : Fin n → SpatialTestFunction) :
    (∀ i, (∀ ω, Integrable (fun x => deriv (f i).1 x * Real.log ((U ω).1 x))) ∧
      Integrable (fun ω => slopePairing (f i) (U ω)) P) ∧
    HasGaussianLaw (fun ω i => slopePairing (f i) (U ω)) P ∧
    (∀ i, (∫ ω, slopePairing (f i) (U ω) ∂P) = 0) ∧
    ∀ i j,
      Integrable (fun x => (f i).1 x * (f j).1 x) (volume : Measure ℝ) ∧
      Integrable (fun ω => slopePairing (f i) (U ω) * slopePairing (f j) (U ω)) P ∧
      (∫ ω, slopePairing (f i) (U ω) * slopePairing (f j) (U ω) ∂P) =
        ∫ x, (f i).1 x * (f j).1 x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.slopePairing_fin_family_gaussian_provider P S Z hZ s t hst U hU n f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END

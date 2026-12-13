-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.ApproximateStein

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology Convolution

namespace KPZInvariance

theorem steinCoefficient_endpoint_identity (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (f : SpatialTestFunction) :
    (∀ x₁ : ℝ,
      Integrable (fun x₂ => deriv f.1 x₂ * φ.covariancePrimitive ε (x₂ - x₁)) ∧
      Integrable (fun x₂ => f.1 x₂ * φ.covariance ε (x₂ - x₁)) ∧
      -(∫ x₂, deriv f.1 x₂ * φ.covariancePrimitive ε (x₂ - x₁)) =
        (∫ x₂, f.1 x₂ * φ.covariance ε (x₂ - x₁)) ∧
      (∫ x₂, f.1 x₂ * φ.covariance ε (x₂ - x₁)) = (φ.covariance ε ⋆ f.1) x₁) ∧
    Integrable (fun x : ℝ × ℝ =>
      f.1 x.1 * deriv f.1 x.2 * φ.covariancePrimitive ε (x.2 - x.1))
      ((volume : Measure ℝ).prod volume) ∧
    -(∫ x : ℝ × ℝ, f.1 x.1 * deriv f.1 x.2 *
      φ.covariancePrimitive ε (x.2 - x.1) ∂(volume : Measure ℝ).prod volume) =
        steinCoefficient φ ε f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.steinCoefficient_endpoint_identity_provider φ ε f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END

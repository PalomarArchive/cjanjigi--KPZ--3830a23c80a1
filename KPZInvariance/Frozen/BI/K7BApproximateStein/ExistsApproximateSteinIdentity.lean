-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.ApproximateStein

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology Convolution

namespace KPZInvariance

theorem exists_approximate_stein_identity {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    ∃ (Z : Ω → PositiveProfile) (E : (ℝ × ℝ) × Ω → ℝ),
      IsMollifiedPartitionC1Version S b φ ε s T ν Z ∧
      IsPathFunctionalJExpectationVersion S b φ ε s T ν E ∧
      (∀ x₁ x₂ ω, |E ((x₁, x₂), ω)| ≤
        1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε) ∧
      ∀ f : SpatialTestFunction,
        (∀ ω, Integrable (fun x => deriv f.1 x * Real.log ((Z ω).1 x))) ∧
        Integrable (fun ω => slopePairing f (Z ω)) P ∧
        ∀ (F : ℝ → ℝ), GaussianAnalysis.is_bounded_c1 F →
          Integrable (fun ω => slopePairing f (Z ω) * F (slopePairing f (Z ω))) P ∧
          Integrable (fun ω => deriv F (slopePairing f (Z ω))) P ∧
          (∀ x : ℝ × ℝ, Integrable (fun ω =>
            deriv F (slopePairing f (Z ω)) * E (x, ω)) P) ∧
          Integrable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
            (deriv F (slopePairing f (Z q.2)) * E q))
            (((volume : Measure ℝ).prod volume).prod P) ∧
          Integrable (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2 *
            (∫ ω, deriv F (slopePairing f (Z ω)) * E (x, ω) ∂P))
            ((volume : Measure ℝ).prod volume) ∧
          (∫ ω, slopePairing f (Z ω) * F (slopePairing f (Z ω)) ∂P) =
            steinCoefficient φ ε f * (∫ ω, deriv F (slopePairing f (Z ω)) ∂P) -
              ∫ x : ℝ × ℝ, f.1 x.1 * deriv f.1 x.2 *
                (∫ ω, deriv F (slopePairing f (Z ω)) * E (x, ω) ∂P)
                ∂(volume : Measure ℝ).prod volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_approximate_stein_identity_provider P S b φ ε hε s T hT ν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END

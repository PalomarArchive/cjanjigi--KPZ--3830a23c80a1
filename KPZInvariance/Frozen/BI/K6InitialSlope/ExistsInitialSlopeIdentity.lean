-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.InitialSlope

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem exists_initialSlope_identity {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    ∃ (Z : Ω → PositiveProfile) (U : ℝ × Ω → ℝ) (C : (ℝ × ℝ) × Ω → ℝ),
      IsMollifiedPartitionC1Version S b φ ε s T ν Z ∧
      IsInitialSlopeInsertionVersion S b φ ε s T ν U ∧
      IsTerminalCovariancePrimitiveVersion S b φ ε s T ν C ∧
      (∀ x₁ x₂ ω, |C ((x₁, x₂), ω)| ≤ 1 / 2) ∧
      ∀ f : SpatialTestFunction,
        (∀ ω, Integrable (fun x => deriv f.1 x * Real.log ((Z ω).1 x))) ∧
        Integrable (fun q : ℝ × Ω => f.1 q.1 * U q) ((volume : Measure ℝ).prod P) ∧
        (∀ᵐ ω ∂P, Integrable (fun x => f.1 x * U (x, ω))) ∧
        ∀ (F : ℝ → ℝ), GaussianAnalysis.is_bounded_c1 F →
          Integrable (fun ω => F (slopePairing f (Z ω)) *
            (∫ x, f.1 x * U (x, ω))) P ∧
          (∀ x₁ x₂, Integrable (fun ω => deriv F (slopePairing f (Z ω)) *
            C ((x₁, x₂), ω)) P) ∧
          Integrable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
            (deriv F (slopePairing f (Z q.2)) * C q))
            (((volume : Measure ℝ).prod volume).prod P) ∧
          Integrable (fun p : ℝ × ℝ => f.1 p.1 * deriv f.1 p.2 *
            (∫ ω, deriv F (slopePairing f (Z ω)) * C (p, ω) ∂P))
            ((volume : Measure ℝ).prod volume) ∧
          (∫ ω, F (slopePairing f (Z ω)) * (∫ x, f.1 x * U (x, ω)) ∂P) =
            -(∫ p : ℝ × ℝ, f.1 p.1 * deriv f.1 p.2 *
              (∫ ω, deriv F (slopePairing f (Z ω)) * C (p, ω) ∂P)
              ∂(volume : Measure ℝ).prod volume) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_initialSlope_identity_provider P S b φ ε hε s T hT ν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END

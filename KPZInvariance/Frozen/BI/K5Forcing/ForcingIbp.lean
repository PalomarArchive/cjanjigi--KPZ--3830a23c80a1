-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.Forcing

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem forcing_ibp {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F) :
    ∃ (Z : Ω → PositiveProfile) (A : ℝ × Ω → ℝ) (B : (ℝ × ℝ) × Ω → ℝ),
      IsMollifiedPartitionC1Version S b φ ε s T ν Z ∧
      IsForcingInsertionVersion S b φ ε s T ν A ∧
      IsForcingCovarianceInsertionVersion S b φ ε s T ν B ∧
      (∀ᵐ ω ∂P, Integrable (fun x => f.1 x * A (x, ω))) ∧
      Integrable (fun q : ℝ × Ω => f.1 q.1 * A q) ((volume : Measure ℝ).prod P) ∧
      Integrable (fun ω => F (slopePairing f (Z ω)) *
        (∫ x, f.1 x * A (x, ω))) P ∧
      (∀ x : ℝ × ℝ, Integrable (fun ω =>
        deriv F (slopePairing f (Z ω)) * B (x, ω)) P) ∧
      Integrable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
        (deriv F (slopePairing f (Z q.2)) * B q))
          ((volume : Measure (ℝ × ℝ)).prod P) ∧
      Integrable (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2 *
        (∫ ω, deriv F (slopePairing f (Z ω)) * B (x, ω) ∂P)) ∧
      (∀ (M N : ℝ), 0 ≤ M → 0 ≤ N →
        (∀ z, |deriv (φ.covariance ε) z| ≤ M) → (∀ y, |deriv F y| ≤ N) →
        ∀ x : ℝ × ℝ, ∀ᵐ ω ∂P,
          |f.1 x.1 * deriv f.1 x.2 *
            (deriv F (slopePairing f (Z ω)) * B (x, ω))| ≤
              (T : ℝ) * M * N * |f.1 x.1 * deriv f.1 x.2|) ∧
      (∫ ω, F (slopePairing f (Z ω)) * (∫ x, f.1 x * A (x, ω)) ∂P) =
        ∫ x : ℝ × ℝ, f.1 x.1 * deriv f.1 x.2 *
          (∫ ω, deriv F (slopePairing f (Z ω)) * B (x, ω) ∂P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.forcing_ibp_provider P S b φ ε hε s T hT ν f F hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import KPZErgodicity.Main.Shape.CesaroPointConeTransfer
public import KPZErgodicity.Frozen.Main.CrossTimeBounds.CrossTimeFlankBounds

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

/-- `pr:buslim`: transfer the dense cross-time bounds to the completed law,
retaining the positive gap and the shared quotient and recovery sums. -/
theorem extended_point_cone_bounds_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∃ E : Set (ExtendedSpace HermiteSobolev.HDual D),
      @MeasurableSet _ (extendedSigma ν) E ∧ extendedProbability ν E = 1 ∧
      ∀ p ∈ E, ∀ lam C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
        ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
          ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
            ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
              is_point_source_ratio (Z p.1) r z q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
              is_flank_recovery_sum (Z p.1) (F p lam .plus) (F p lam .minus) q upper ∧
              is_flank_recovery_sum (Z p.1) (F p lam .minus) (F p lam .plus) q lower ∧
              ratio ≤ (1 + eps) ^ 2 * upper ∧
              (1 + eps) ^ (-3 : ℤ) * lower ≤ ratio := by
  -- Feed the sealed dense cross-time event for this same completed law into `pr:buslim`.
  exact cesaro_point_cone_transfer ι P W hW hrecall Z hZ BM hBM D hdense ν
    hconstructed F hF
    (cross_time_flank_bounds ι P W hW hrecall Z hZ BM hBM D hdense ν hconstructed)

end KPZErgodicity

end

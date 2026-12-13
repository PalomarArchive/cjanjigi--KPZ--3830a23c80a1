module

public import KPZErgodicity.Main.Shape.CesaroPointRatioTransfer
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.ExtendedPointConeBounds

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

/-- `eq:buslimhat`: the signed cone bounds yield the unsigned ratio limit
on the completed Cesàro law. -/
theorem extended_point_ratio_limit_provider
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
      ∀ p ∈ E, ∀ lam : ℝ, lam ∉ extendedExceptionalSlopes (F p) →
        ∃ hlam : lam ∈ equalSignDomain (F p),
          ∀ C eps : ℝ, 0 < C → 0 < eps →
            ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
              ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
                ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
                  is_point_source_ratio (Z p.1) r z q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
                  |ratio - Real.exp (unsignedBusemann (F p) ⟨lam,hlam⟩ q)| < eps := by
  -- Transfer the sealed positive-gap cone event for this exact completed law and extension.
  exact cesaro_point_ratio_transfer ι P W hW Z hZ BM hBM D hdense ν hconstructed F hF
    (extended_point_cone_bounds ι P W hW hrecall Z hZ BM hBM D hdense ν hconstructed F hF)

end KPZErgodicity

end

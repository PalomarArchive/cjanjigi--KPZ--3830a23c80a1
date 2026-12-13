module

public import KPZErgodicity.Main.Shape.CesaroFlankShapeEvents
public import KPZErgodicity.Main.Shape.CesaroCrossTimeFlanks

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

/-- Cross-time flank bounds on the Cesàro law. Source: `Bus-bnds2` (KE46). -/
theorem cross_time_flank_bounds_provider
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
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    ∃ delta : (kappa mu : D) → (kappa : ℝ) < mu →
        (eps C tau : Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      ∀ᵐ p ∂extendedProbability ν,
        ∀ (kappa mu : D) (hkm : (kappa : ℝ) < mu)
          (eps C tau : Set.Ioi (0 : ℝ)),
          ∃ R : Set.Iio (-C.1),
            ∀ lam ∈ Set.Icc ((kappa : ℝ) + eps.1) ((mu : ℝ) - eps.1),
              (∀ s ∈ Set.Icc (-C.1) C.1, ∀ x ∈ Set.Icc (-C.1) C.1,
                ∀ (t y : ℝ) (hst : s < t), ∀ r : ℝ, r ≤ R.1 → ∀ z : ℝ,
                  |z / r + lam| < (delta kappa mu hkm eps C tau).1 →
                    ∃ ratio sum : ℝ,
                      is_point_source_ratio (Z p.1) r z s x t y ratio ∧
                      is_flank_recovery_sum (Z p.1)
                        (extendedBusemann p mu) (extendedBusemann p kappa)
                        ⟨(s,x,t,y),hst⟩ sum ∧ ratio ≤ (1 + eps.1) * sum) ∧
              (∀ q ∈ recoveryEndpointCompact C.1 tau.1,
                ∀ r : ℝ, r ≤ R.1 → ∀ z : ℝ,
                  |z / r + lam| < (delta kappa mu hkm eps C tau).1 →
                    ∃ ratio sum : ℝ,
                      is_point_source_ratio (Z p.1) r z
                        q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
                      is_flank_recovery_sum (Z p.1)
                        (extendedBusemann p kappa) (extendedBusemann p mu) q sum ∧
                      ((1 + eps.1) ^ 2)⁻¹ * sum ≤ ratio) := by
  classical
  -- Retain density in the approved interface and mark its intentional discard locally.
  have _hdense : Dense D := hdense
  -- Obtain the common Green and dense cocycle shape events on this law.
  have hshape := cesaro_flank_shape_events ι P W hW hrecall Z hZ BM hBM
    D ν hconstructed
  -- KE46 returns the whole common event and its existential cone width.
  exact cesaro_dense_cross_time_flanks_ae ι P W hW Z hZ BM hBM D ν
    hconstructed hshape.1 hshape.2

end KPZErgodicity

end

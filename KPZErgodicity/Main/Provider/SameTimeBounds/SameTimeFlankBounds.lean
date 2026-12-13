module

public import KPZErgodicity.Main.Shape.CesaroFlankShapeEvents
public import KPZErgodicity.Main.Shape.CesaroCrossTimeFlanks

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped Topology

/-- Same-time flank bounds on the Cesàro law. Source: `Bus-bnds` (KE44). -/
theorem same_time_flank_bounds_provider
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
        (eps C : Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      ∀ᵐ p ∂extendedProbability ν,
        ∀ (kappa mu : D) (hkm : (kappa : ℝ) < mu) (eps C : Set.Ioi (0 : ℝ)),
          ∃ R : Set.Iio (-C.1),
            ∀ lam ∈ Set.Icc ((kappa : ℝ) + eps.1) ((mu : ℝ) - eps.1),
              ∀ t ∈ Set.Icc (-C.1) C.1, ∀ x ∈ Set.Icc (-C.1) C.1,
                ∀ r : ℝ, r ≤ R.1 → ∀ z : ℝ,
                  |z / r + lam| < (delta kappa mu hkm eps C).1 →
                    (∀ y : ℝ, x < y → ∃ ratio : ℝ,
                      is_point_source_ratio (Z p.1) r z t x t y ratio ∧
                      ratio ≤ (1 + eps.1) *
                        Real.exp (extendedBusemann p mu ((t,x),(t,y)))) ∧
                    (∀ y : ℝ, y < x → ∃ ratio : ℝ,
                      is_point_source_ratio (Z p.1) r z t x t y ratio ∧
                      ratio ≤ (1 + eps.1) *
                        Real.exp (extendedBusemann p kappa ((t,x),(t,y)))) := by
  classical
  -- Retain density in the approved interface and mark its intentional discard locally.
  have _hdense : Dense D := hdense
  let delta : (kappa mu : D) → (kappa : ℝ) < mu →
      (eps C : Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ) :=
    fun _ _ _ eps _ => ⟨eps.1 / 2, div_pos eps.2 (by norm_num)⟩
  refine ⟨delta, ?_⟩
  -- Pull both shape events to the completed Cesàro extension.
  have hshape := cesaro_flank_shape_events ι P W hW hrecall Z hZ BM hBM
    D ν hconstructed
  -- KE44 supplies the requested same-time bounds with the chosen half-width.
  have hsame := cesaro_dense_same_time_flanks_ae ι P W hW Z hZ BM hBM
    D ν hconstructed hshape.1 hshape.2
  refine hsame.mono ?_
  intro p hp k mu hkm eps C
  exact hp k mu hkm eps.1 C.1 eps.2 C.2

end KPZErgodicity

end

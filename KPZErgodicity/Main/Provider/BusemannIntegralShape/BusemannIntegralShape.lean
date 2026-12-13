module

public import KPZErgodicity.Main.Provider.GreenShape.GreenShape
public import KPZErgodicity.Main.Shape.SignedSpatialVelocityShape
public import KPZErgodicity.Main.Busemann.CesaroLimitMarginals
public import KPZErgodicity.Main.Shape.BusemannVelocityFromShape

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The signed Busemann interval integral has the logarithmic shape bounds
from the common Green and spatial velocity events. Source: `int-shape`, KE42. -/
theorem busemann_integral_shape_provider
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
    ∀ᵐ p ∂extendedProbability ν, ∀ (mu : ℝ) (sig : BusemannSign)
      (I : VelocityInterval) (C : ℝ), 0 < C → ∀ eps : ℝ, 0 < eps →
        ∃ R : Set.Iio (0 : ℝ), ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
          ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
            ∃ mass : Set.Ioi (0 : ℝ),
              is_busemann_velocity_integral (Z p.1) (F p) mu sig I r t x mass ∧
              Real.log mass.1 ≤ eps * |r.1| + (|mu| + 4) * |x| +
                |r.1| * velocityIntervalRate mu I ∧
              -eps * |r.1| - (|mu| + 4) * |x| + |r.1| * velocityIntervalRate mu I ≤
                Real.log mass.1 := by
  classical
  have hclaw := hconstructed
  obtain ⟨U, hreadout, hkernel, _, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure P.1 := P.property.1
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  -- Move the original-law Green event to the completed base, then to the extension.
  have hgreen0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∃ hz : green_positive (Z ω), ∀ C : ℝ, 0 < C →
        Tendsto (greenExpandingBoxError ⟨Z ω, hz⟩ C) atTop (𝓝 0) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact (green_shape_provider P.1 W hW Z hZ)
  have hgreen : ∀ᵐ p ∂extendedProbability ν,
      ∃ hz : green_positive (Z p.1), ∀ C : ℝ, 0 < C →
        Tendsto (greenExpandingBoxError ⟨Z p.1, hz⟩ C) atTop (𝓝 0) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hgreen0
  -- Keep the simultaneous signed envelope on the same extended sample.
  have hvel := signed_spatial_velocity_shape_ae ι P W hW hrecall Z hZ BM hBM
    D hdense ν hclaw F hF
  filter_upwards [hgreen, hvel] with p hpgreen hpvel
  intro mu sig I C hC eps heps
  obtain ⟨hz, hshape⟩ := hpgreen
  -- Apply the deterministic integral estimate to the original field at unit Green scale and the chosen sign.
  exact busemann_integral_shape_from_spatial_velocity ⟨Z p.1, hz⟩ (F p) mu sig
    (hshape 1 zero_lt_one) (fun η hη => by
      obtain ⟨A, hA, hb⟩ := hpvel mu sig η hη
      exact ⟨A, hA, fun a v ha => hb a ha v⟩) I C hC eps heps

end KPZErgodicity

end

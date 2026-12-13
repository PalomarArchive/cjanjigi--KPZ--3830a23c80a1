module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZErgodicity.Frozen.Main.GreenShape.GreenShape
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalType
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalRate
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.IsTiltedVelocityIntegral
public import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape

/-! Provider for the exact `tilted_integral_shape` statement, using the Green
shape witness supplied by `green_shape` (KE42, `int-shape2`). -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

/-- The almost sure Green shape witness yields the complete tilted integral
estimate for every tilt, velocity interval, and bounded terminal box (KE42,
`int-shape2`). -/
theorem tilted_integral_shape_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (mu : ℝ) (I : VelocityInterval) (C : ℝ), 0 < C →
      ∀ eps : ℝ, 0 < eps → ∃ R : Set.Iio (0 : ℝ),
        ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
          ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
            ∃ mass : Set.Ioi (0 : ℝ), is_tilted_velocity_integral (Z ω) mu I r t x mass ∧
              Real.log mass.1 ≤ eps * |r.1| + (|mu| + 4) * |x| +
                |r.1| * velocityIntervalRate mu I ∧
              -eps * |r.1| - (|mu| + 4) * |x| + |r.1| * velocityIntervalRate mu I ≤
                Real.log mass.1 := by
  -- Restrict to the conull event with a positive Green function and its full box shape.
  filter_upwards [green_shape P W hW Z hZ] with ω hω
  obtain ⟨hz, hshape⟩ := hω
  -- The deterministic theorem keeps that same witness and all of its shape bounds.
  exact tilted_integral_shape_from_green_shape ⟨Z ω, hz⟩ hshape

end KPZErgodicity

end

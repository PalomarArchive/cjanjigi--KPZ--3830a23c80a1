-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalType
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalRate
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.IsTiltedVelocityIntegral
public import KPZErgodicity.Main.Provider.TiltedIntegralShape.TiltedIntegralShape

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

theorem tilted_integral_shape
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
                Real.log mass.1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.tilted_integral_shape_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END

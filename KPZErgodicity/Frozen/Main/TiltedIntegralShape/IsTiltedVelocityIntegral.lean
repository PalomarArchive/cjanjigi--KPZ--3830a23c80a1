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
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocitySourceInterval
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.TiltedVelocityIntegrand

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

def is_tilted_velocity_integral (z : GreensCDRP.NormalizedGreenFunction)
    (mu : ℝ) (I : VelocityInterval) (r : Set.Iio (0 : ℝ))
    (t x : ℝ) (mass : Set.Ioi (0 : ℝ)) : Prop :=
  ∃ hrt : r.1 < t,
    IntegrableOn (tiltedVelocityIntegrand z mu r.1 t x hrt) (velocitySourceInterval I r) ∧
      mass.1 = ∫ w in velocitySourceInterval I r, tiltedVelocityIntegrand z mu r.1 t x hrt w

end KPZErgodicity

end

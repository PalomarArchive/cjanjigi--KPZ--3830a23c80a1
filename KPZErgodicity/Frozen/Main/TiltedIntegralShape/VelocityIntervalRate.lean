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
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityInterval
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.IntegralQuadraticRate

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

noncomputable def velocityIntervalRate (mu : ℝ) (I : VelocityInterval) : ℝ :=
  sSup (integralQuadraticRate mu '' velocityInterval I)

end KPZErgodicity

end

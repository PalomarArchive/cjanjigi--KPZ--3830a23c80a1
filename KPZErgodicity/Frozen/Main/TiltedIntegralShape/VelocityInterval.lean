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

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

def velocityInterval (I : VelocityInterval) : Set ℝ :=
  {v | I.1.1 < (v : EReal) ∧ (v : EReal) < I.1.2}

end KPZErgodicity

end

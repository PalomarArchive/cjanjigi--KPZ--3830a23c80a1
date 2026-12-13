module

public import GreensCDRP.Frozen.SHE.SheGreen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import KPZErgodicity.Frozen.Main.GreenGrid.PositiveGreenFunction
public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.CghParabolicHeight

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

noncomputable def cghLocalOscillation (z : PositiveGreenFunction)
    (t : Set.Ioi (0 : ℝ)) (ε : Set.Ioc (0 : ℝ) 1) (x : ℝ) : ℝ :=
  sSup ((fun w => |cghParabolicHeight z t w - cghParabolicHeight z t x|) ''
    Set.Icc x (x + (ε : ℝ)))

end KPZErgodicity

end

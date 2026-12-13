module

public import GreensCDRP.Frozen.SHE.SheGreen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import KPZErgodicity.Frozen.Main.GreenGrid.PositiveGreenFunction
public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.CghScaledHeight

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

noncomputable def cghParabolicHeight (z : PositiveGreenFunction)
    (t : Set.Ioi (0 : ℝ)) (x : ℝ) : ℝ :=
  cghScaledHeight z t ⟨1, zero_lt_one⟩ x + x ^ 2 / 2

end KPZErgodicity

end

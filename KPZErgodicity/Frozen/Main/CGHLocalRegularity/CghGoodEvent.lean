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

def cghGoodEvent (t : Set.Ioi (0 : ℝ)) (ε : Set.Ioc (0 : ℝ) 1)
    (s : ℝ≥0) (x : ℝ) : Set PositiveGreenFunction :=
  {z | ∀ y ∈ ({x + (ε : ℝ) - 2, x, x + (ε : ℝ), x + 2} : Set ℝ),
    -(s : ℝ) / 4 ≤ cghParabolicHeight z t y ∧ cghParabolicHeight z t y ≤ (s : ℝ) / 4}

end KPZErgodicity

end

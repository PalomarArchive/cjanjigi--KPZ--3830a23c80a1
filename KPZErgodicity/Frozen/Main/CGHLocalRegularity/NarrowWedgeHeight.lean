module

public import GreensCDRP.Frozen.SHE.SheGreen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import KPZErgodicity.Frozen.Main.GreenGrid.PositiveGreenFunction

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

noncomputable def narrowWedgeHeight (z : PositiveGreenFunction)
    (d : Set.Ioi (0 : ℝ)) (w : ℝ) : ℝ :=
  Real.log (GreensCDRP.sheGreen z.1 1 ⟨(0, 0, (d : ℝ), w), d.2⟩)

end KPZErgodicity

end

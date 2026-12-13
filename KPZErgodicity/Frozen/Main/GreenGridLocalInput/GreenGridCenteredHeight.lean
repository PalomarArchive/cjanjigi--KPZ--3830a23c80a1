module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import KPZErgodicity.Frozen.Main.GreenGrid.PositiveGreenFunction
public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.NarrowWedgeHeight

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

noncomputable def greenGridCenteredHeight (z : PositiveGreenFunction)
    (d : Set.Ioi (0 : ℝ)) : ℝ :=
  narrowWedgeHeight z d 0 + (d : ℝ) / 24

end KPZErgodicity

end

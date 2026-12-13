module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import KPZErgodicity.Frozen.Main.GreenGrid.PositiveGreenFunction
public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.NarrowWedgeHeight

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

noncomputable def greenGridSpatialOscillation (z : PositiveGreenFunction)
    (d : Set.Ioi (0 : ℝ)) : ℝ :=
  sSup ((fun w => |narrowWedgeHeight z d w - narrowWedgeHeight z d 0 +
    w ^ 2 / (2 * (d : ℝ))|) '' Set.Icc (0 : ℝ) 1)

end KPZErgodicity

end

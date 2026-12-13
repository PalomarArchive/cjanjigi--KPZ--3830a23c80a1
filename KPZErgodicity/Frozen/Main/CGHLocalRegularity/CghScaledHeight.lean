module

public import GreensCDRP.Frozen.SHE.SheGreen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import KPZErgodicity.Frozen.Main.GreenGrid.PositiveGreenFunction
public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.NarrowWedgeHeight

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

noncomputable def cghScaledHeight (z : PositiveGreenFunction)
    (t α : Set.Ioi (0 : ℝ)) (x : ℝ) : ℝ :=
  (t : ℝ) ^ (-(1 / 3 : ℝ)) *
    (narrowWedgeHeight z ⟨(α : ℝ) * t, mul_pos α.2 t.2⟩
      ((t : ℝ) ^ (2 / 3 : ℝ) * x) + (α : ℝ) * t / 24)

end KPZErgodicity

end

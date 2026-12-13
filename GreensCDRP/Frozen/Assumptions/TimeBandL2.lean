module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace GreensCDRP

open MeasureTheory

def timeBandL2 (a b : EReal) (_hab : a < b) : Set (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :=
  {f | ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (p.1 : EReal) ∉ Set.Icc a b → f p = 0}

end GreensCDRP

end

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

abbrev L2 := Lp ℝ 2 (volume : Measure (ℝ × ℝ))

end HermiteSobolev

end

end

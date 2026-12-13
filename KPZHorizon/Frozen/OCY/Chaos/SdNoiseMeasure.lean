module

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory

namespace KPZHorizon

noncomputable def sdNoiseMeasure : Measure (ℤ × ℝ) :=
  Measure.count.prod volume

end KPZHorizon

end

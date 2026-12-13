module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GaussianAnalysis

noncomputable def timeCellPart {S : Type*} [MeasurableSpace S]
    (ν : Measure S) (C : Set ℝ) (hC : MeasurableSet C)
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) : Lp ℝ 2 ((volume : Measure ℝ).prod ν) :=
  ((Lp.memLp k).indicator (hC.prod MeasurableSet.univ)).toLp
    ((C ×ˢ Set.univ).indicator (fun z => k z))

end GaussianAnalysis

end

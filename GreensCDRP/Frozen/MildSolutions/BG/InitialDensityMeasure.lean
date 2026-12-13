module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

noncomputable def initialDensityMeasure (X₀ : C(ℝ, ℝ)) : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ z))

end GreensCDRP

end

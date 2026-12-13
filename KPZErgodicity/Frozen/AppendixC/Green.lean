module

public import GreensCDRP.Setting.GreenFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The physical Green kernel `Z(t,x | s,y)` at temperature parameter one (`lm:comp`).
The strict time guard is part of its domain. -/
noncomputable def green (z : GreensCDRP.NormalizedGreenFunction) (s y t x : ℝ) (hst : s < t) : ℝ :=
  GreensCDRP.greenFunction z 1 s y t x hst

end KPZErgodicity.AppendixC

end

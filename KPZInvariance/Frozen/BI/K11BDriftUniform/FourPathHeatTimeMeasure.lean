module

public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def fourPathHeatTimeMeasure : Measure (Ioi (0 : ℝ)) :=
  (volume : Measure ℝ).comap (fun v : Ioi (0 : ℝ) => v.1)

end KPZInvariance

end

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable instance noiseTestMeasurableSpace :
    MeasurableSpace (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) := borel _

end KPZInvariance

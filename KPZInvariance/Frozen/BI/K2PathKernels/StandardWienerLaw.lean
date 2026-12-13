module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

abbrev StandardWienerLaw :=
  {ν : ProbabilityMeasure C(ℝ≥0, ℝ) //
    IsBrownianReal (fun u w => w u) ν.toMeasure}

end KPZInvariance

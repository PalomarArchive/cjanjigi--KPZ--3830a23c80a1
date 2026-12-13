module

public import KPZInvariance.Frozen.BI.K2PathKernels.ReferencePathLaw
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def referencePairLaw (ν : StandardWienerLaw) (T : ℝ≥0)
    (x : Fin 2 → ℝ) :
    Measure (C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
  (referencePathLaw ν T (x 0)).prod (referencePathLaw ν T (x 1))

end KPZInvariance

end

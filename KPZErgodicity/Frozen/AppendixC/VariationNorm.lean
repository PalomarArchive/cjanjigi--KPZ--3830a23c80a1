module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The unhalved variation norm `‖P-Q‖TV` in `lm:var-dist`.
Both measures are probabilities, so the signed variation mass is finite. -/
noncomputable def variationNorm {Ω : Type*} [MeasurableSpace Ω] (P Q : ProbabilityMeasure Ω) : ℝ :=
  (((P : Measure Ω).toSignedMeasure - (Q : Measure Ω).toSignedMeasure).totalVariation
    univ).toReal

end KPZErgodicity.AppendixC

end

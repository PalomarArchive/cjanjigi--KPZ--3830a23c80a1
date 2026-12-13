module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.PastLE

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

abbrev stationaryTailField (E : Type*) [MeasurableSpace E] : MeasurableSpace (ℤ → E) :=
  ⨅ s : ℤ, pastLE (fun _ : ℤ => E) s

end ExtremeDecomposition

end

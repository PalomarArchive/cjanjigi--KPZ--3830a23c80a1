module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessCoordinate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

@[instance_reducible]
def coordinateField {S : Type*} (E : S → Type*) [∀ s, MeasurableSpace (E s)]
    (I : Set S) : MeasurableSpace (ProcessPath E) :=
  ⨆ s : I, MeasurableSpace.comap (processCoordinate s.val) inferInstance

end ExtremeDecomposition

end

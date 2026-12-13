module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IntegerShift
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryTailField

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

abbrev stationaryInvariantTailField (E : Type*) [MeasurableSpace E] :
    MeasurableSpace (ℤ → E) :=
  @MeasurableSpace.invariants (ℤ → E) (stationaryTailField E) (integerShift 1)

end ExtremeDecomposition

end

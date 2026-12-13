module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeShift
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeTailField

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

abbrev rationalTimeInvariantTailField (E : Type*) [MeasurableSpace E] :
    MeasurableSpace (ProcessPath (fun _ : ℚ => E)) :=
  ⨅ q : ℚ, @MeasurableSpace.invariants _ (rationalTimeTailField E) (rationalTimeShift q)

end ExtremeDecomposition

end

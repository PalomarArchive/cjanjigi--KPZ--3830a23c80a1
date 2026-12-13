module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Core.SufficientField.FamilyInvariantMeasures

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

abbrev realTimeStationaryDistributions {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) := familyInvariantMeasures p

end ExtremeDecomposition

end

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def stationaryDistributions {E : Type*} [MeasurableSpace E] (p : MarkovKernel E) :
    Set (ProbabilityMeasure E) := {ν | IsInvariantMeasure p ν}

end ExtremeDecomposition

end

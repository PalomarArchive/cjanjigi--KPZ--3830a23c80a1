module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def rationalTimeStationaryDistributions {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) : Set (ProbabilityMeasure E) :=
  {ν | ∀ (q : ℚ) (hq : 0 ≤ q),
    IsInvariantMeasure (p ⟨(q : ℝ), Rat.cast_nonneg.mpr hq⟩) ν}

end ExtremeDecomposition

end

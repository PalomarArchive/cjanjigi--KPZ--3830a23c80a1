module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def realTimeTransitions {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) : TransitionKernels (fun _ : ℝ => E) :=
  fun s t h => (p ⟨t - s, (sub_pos.mpr h).le⟩).val

end ExtremeDecomposition

end

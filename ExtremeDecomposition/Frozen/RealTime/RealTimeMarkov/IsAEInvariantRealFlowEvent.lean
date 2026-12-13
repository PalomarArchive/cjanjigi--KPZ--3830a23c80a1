module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def IsAEInvariantRealFlowEvent {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ → Ω → Ω)
    (P : ProbabilityMeasure Ω) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ ∀ t : ℝ, ∀ᵐ ω ∂(P : Measure Ω), ω ∈ A ↔ θ t ω ∈ A

end ExtremeDecomposition

end

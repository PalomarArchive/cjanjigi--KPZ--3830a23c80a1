module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def IsErgodicRealFlow {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ → Ω → Ω)
    (P : ProbabilityMeasure Ω) : Prop :=
  (∀ t : ℝ, MeasurePreserving (θ t) (P : Measure Ω) (P : Measure Ω)) ∧
    ∀ A : Set Ω, MeasurableSet A →
      (∀ t : ℝ, ∀ᵐ ω ∂(P : Measure Ω), ω ∈ A ↔ θ t ω ∈ A) →
        (P : Measure Ω) A = 0 ∨ (P : Measure Ω) A = 1

end ExtremeDecomposition

end

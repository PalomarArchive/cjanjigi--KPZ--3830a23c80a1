module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def HasSupportLimitProperty {Ω : Type*} [m : MeasurableSpace Ω]
    (W : Set (Ω → ℝ)) : Prop :=
  ∀ (μ : ℕ → ProbabilityMeasure Ω) (l : (Ω → ℝ) → ℝ),
    (∀ f ∈ W, (∀ n : ℕ, Integrable f (μ n : Measure Ω)) ∧
      Tendsto (fun n => ∫ ω, f ω ∂(μ n : Measure Ω)) atTop (𝓝 (l f))) →
    ∃ ν : ProbabilityMeasure Ω, ∀ f ∈ W,
      Integrable f (ν : Measure Ω) ∧ l f = ∫ ω, f ω ∂(ν : Measure Ω)

end ExtremeDecomposition

end

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def TendstoBoundedly {Ω : Type*} (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  (∀ ω : Ω, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) ∧
    ∃ C : ℝ, ∀ (n : ℕ) (ω : Ω), |f n ω| ≤ C

end ExtremeDecomposition

end

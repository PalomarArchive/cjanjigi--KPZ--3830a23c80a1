module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def TendstoOnFamily {Ω : Type*} [MeasurableSpace Ω] (W : Set (Ω → ℝ))
    (Pn : ℕ → ProbabilityMeasure Ω) (P : ProbabilityMeasure Ω) : Prop :=
  ∀ f ∈ W, (∀ n : ℕ, Integrable f (Pn n : Measure Ω)) ∧
    Integrable f (P : Measure Ω) ∧
    Tendsto (fun n => ∫ ω, f ω ∂(Pn n : Measure Ω)) atTop
      (𝓝 (∫ ω, f ω ∂(P : Measure Ω)))

end ExtremeDecomposition

end

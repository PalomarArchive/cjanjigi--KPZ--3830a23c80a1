module

public import KPZErgodicity.Frozen.AppendixE.Cocycle

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `f` is a measurable invariant graph, with a separate a.e. identity for each time (`fi-inv`). -/
def Cocycle.is_invariant_graph
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓}
    (D : Cocycle (X := X) B)
    (f : Ω → X) : Prop :=
  Measurable f ∧ ∀ t : ℝ≥0, 0 < t →
    ∀ᵐ ω ∂𝔓, D.phi t ω (f ω) = f (B.theta (t : ℝ) ω)

end KPZErgodicity.AppendixE

end

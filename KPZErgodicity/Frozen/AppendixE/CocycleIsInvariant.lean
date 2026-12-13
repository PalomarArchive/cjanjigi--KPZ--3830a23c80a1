module

public import KPZErgodicity.Frozen.AppendixE.CocycleSkewProduct

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- Invariance of a joint probability for the RDS, including its base marginal (`app:RDS`). -/
def Cocycle.is_invariant
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓}
    (D : Cocycle (X := X) B)
    (ρ : Measure (Ω × X)) : Prop :=
  IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = 𝔓 ∧
    ∀ t : ℝ≥0, 0 < t → ρ.map (D.skewProduct t) = ρ

end KPZErgodicity.AppendixE

end

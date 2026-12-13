module

public import KPZErgodicity.Frozen.AppendixE.CocycleEvolveLaw

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- Invariance of `P` under the Markov transition laws, as in `1to1`. -/
def Cocycle.is_stationary
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) : Prop :=
  ∀ t : ℝ≥0, 0 < t → D.evolveLaw t P = P

end KPZErgodicity.AppendixE

end

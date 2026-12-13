module

public import KPZErgodicity.Frozen.AppendixE.Cocycle

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `φ(t,ω)P`, the state pushforward used in `def-mu` and `Th-inv`.
Slab measurability of `φ` ensures that every state map in this formula is measurable. -/
noncomputable def Cocycle.pushforward
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓}
    (D : Cocycle (X := X) B)
    (t : ℝ≥0) (ω : Ω)
    (P : ProbabilityMeasure X) : ProbabilityMeasure X := P.map (D.phi t ω)

end KPZErgodicity.AppendixE

end

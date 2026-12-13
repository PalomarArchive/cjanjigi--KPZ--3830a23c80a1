module

public import KPZErgodicity.Frozen.AppendixE.Cocycle

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `Θ_t`, the skew-product map in `app:RDS`. -/
def Cocycle.skewProduct
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓}
    (D : Cocycle (X := X) B)
    (t : ℝ≥0) (z : Ω × X) : Ω × X :=
  (B.theta (t : ℝ) z.1, D.phi t z.1 z.2)

end KPZErgodicity.AppendixE

end

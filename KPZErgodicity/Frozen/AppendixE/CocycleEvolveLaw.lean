module

public import KPZErgodicity.Frozen.AppendixE.Cocycle

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `P Q_t`, the state law from an input of law `P` independent of the noise (`1to1`). -/
noncomputable def Cocycle.evolveLaw
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (t : ℝ≥0) (P : ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ⟨(𝔓.prod (P : Measure X)).map (fun z : Ω × X => D.phi t z.1 z.2), inferInstance⟩

end KPZErgodicity.AppendixE

end

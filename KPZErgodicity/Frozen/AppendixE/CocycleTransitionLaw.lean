module

public import KPZErgodicity.Frozen.AppendixE.Cocycle

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `Q_t(x,·)`, the abstract transition law corresponding to `SHE-kernel` in `app:RDS`. -/
noncomputable def Cocycle.transitionLaw
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (t : ℝ≥0) (x : X) : ProbabilityMeasure X :=
  ⟨𝔓.map (fun ω => D.phi t ω x), inferInstance⟩

end KPZErgodicity.AppendixE

end

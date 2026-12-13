module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBase

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `𝓕⁽ᵂ⁾_{-∞:0}`, the past field defining Markovianity in `app:RDS`. -/
@[instance_reducible]
noncomputable def WhiteNoiseBase.pastField {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝔓 : MeasureTheory.Measure Ω} (B : WhiteNoiseBase 𝔓) : MeasurableSpace Ω :=
  B.slab ⊥ 0

end KPZErgodicity.AppendixE

end

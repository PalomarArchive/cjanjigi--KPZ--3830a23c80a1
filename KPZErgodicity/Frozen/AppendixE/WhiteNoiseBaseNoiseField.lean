module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBase

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `𝓕⁽ᵂ⁾`, the full noise field in `app:RDS`, inside the ambient `𝓕`. -/
@[instance_reducible]
noncomputable def WhiteNoiseBase.noiseField {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝔓 : MeasureTheory.Measure Ω} (B : WhiteNoiseBase 𝔓) : MeasurableSpace Ω :=
  B.slab ⊥ ⊤

end KPZErgodicity.AppendixE

end

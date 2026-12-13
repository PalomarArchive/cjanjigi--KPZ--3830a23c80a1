module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBase

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- Strong mixing of events in a subfield `𝒢` of the ambient field (`syn=>uniq`,
author ruling Q5, 2026-12-10). Each pair of events decorrelates as positive real
time tends to infinity, without a rate or uniformity over event pairs. The type
of `𝒢` records the ambient-field inclusion. Preservation of `𝒢` is not imposed;
the base already preserves the ambient probability measure. -/
def WhiteNoiseBase.is_mixing_on {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝔓 : MeasureTheory.Measure Ω} (B : WhiteNoiseBase 𝔓)
    (𝒢 : Set.Iic mΩ) : Prop :=
  ∀ A : Set Ω, MeasurableSet[𝒢.1] A →
    ∀ C : Set Ω, MeasurableSet[𝒢.1] C →
      Tendsto (fun u : ℝ => 𝔓 (A ∩ B.theta u ⁻¹' C)) atTop
        (nhds (𝔓 A * 𝔓 C))

end KPZErgodicity.AppendixE

end

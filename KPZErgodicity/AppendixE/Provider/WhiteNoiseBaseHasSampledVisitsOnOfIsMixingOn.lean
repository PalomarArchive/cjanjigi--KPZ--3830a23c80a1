module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseIsMixingOn
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseHasSampledVisitsOn
public import ErgodicTheory.SampledVisits

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- Strong mixing gives arbitrarily late backward visits to each positive-mass
subfield event along the sampling set, as used in `syn=>uniq`. -/
theorem WhiteNoiseBase.has_sampled_visits_on_of_is_mixing_on_provider
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝔓 : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure 𝔓]
    (B : WhiteNoiseBase 𝔓) (𝒢 : Set.Iic mΩ) (hmix : B.is_mixing_on 𝒢)
    (T : Set ℝ≥0) (hTc : T.Countable) (hTu : ¬ BddAbove T) :
    B.has_sampled_visits_on 𝒢 T := by
  have _hcountable := hTc
  intro A hA hpos
  -- Lift the event to the ambient field and use its diagonal mixing limit.
  exact ErgodicTheory.sampled_visits_of_mixing_event 𝔓 B.theta B.theta_zero
    B.theta_add B.measure_preserving A (𝒢.2 A hA) hpos (hmix A hA A hA) T hTu

end KPZErgodicity.AppendixE

end

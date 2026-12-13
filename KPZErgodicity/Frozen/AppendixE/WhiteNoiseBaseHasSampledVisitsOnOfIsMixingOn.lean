-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseIsMixingOn
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseHasSampledVisitsOn

import KPZErgodicity.AppendixE.Provider.WhiteNoiseBaseHasSampledVisitsOnOfIsMixingOn

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `syn=>uniq`: strong mixing supplies the base sampling condition for any
countable unbounded `T`. A separated sequence is chosen inside `T`; mixing at all
large real times controls its pairwise differences, which need not lie in `T`. -/
theorem WhiteNoiseBase.has_sampled_visits_on_of_is_mixing_on
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝔓 : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure 𝔓]
   
    (B : WhiteNoiseBase 𝔓) (𝒢 : Set.Iic mΩ) (hmix : B.is_mixing_on 𝒢)
    (T : Set ℝ≥0) (hTc : T.Countable) (hTu : ¬ BddAbove T) :
    B.has_sampled_visits_on 𝒢 T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.WhiteNoiseBase.has_sampled_visits_on_of_is_mixing_on_provider B 𝒢 hmix T hTc hTu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END

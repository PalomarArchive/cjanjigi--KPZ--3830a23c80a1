-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel

import KPZErgodicity.AppendixC.Provider.Extension.SHEModelNoiseShiftNegApply

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `sec:prob-space`, `S9`: the negative-time shift is the inverse source map. -/
theorem SHEModel.noiseShift_neg_apply {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (u : ℝ) (ω : Ω) :
    M.noiseShift (-u) (M.noiseShift u ω) = ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.SHEModel.noiseShift_neg_apply_provider M u ω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END

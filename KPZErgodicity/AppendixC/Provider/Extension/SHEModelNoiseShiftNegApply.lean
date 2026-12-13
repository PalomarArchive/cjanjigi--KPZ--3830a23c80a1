module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `sec:prob-space`, `S9`: the negative-time shift is the inverse source map. -/
theorem SHEModel.noiseShift_neg_apply_provider {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (u : ℝ) (ω : Ω) :
    M.noiseShift (-u) (M.noiseShift u ω) = ω := by
  rw [← M.shift_add, neg_add_cancel, M.shift_zero]

end KPZErgodicity.AppendixCExtension

end

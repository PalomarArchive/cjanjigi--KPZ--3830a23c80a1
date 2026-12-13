module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstBorelSpaceProfile

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `CICM`: joint evaluation is continuous in the source's density topology. -/
@[fun_prop]
theorem continuous_profile_value_provider : Continuous (fun p : Profile × ℝ => p.1.1 p.2) := by
  have h : Continuous (fun f : Profile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    exact inf_le_left.trans inf_le_left
  exact continuous_eval.comp ((h.comp continuous_fst).prodMk continuous_snd)

end KPZErgodicity.AppendixCExtension

end

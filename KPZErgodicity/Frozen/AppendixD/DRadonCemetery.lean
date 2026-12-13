module

public import KPZErgodicity.Frozen.AppendixD.DFullSupport
public import KPZErgodicity.Frozen.AppendixD.Radon

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `d_radon` in `sec:quotient`: distance one from any measure to the cemetery. -/
noncomputable def dRadonCemetery (φ : QuotientTestFamily) : Radon → Radon → ℝ
  | Sum.inl μ, Sum.inl ν => dFullSupport φ μ ν
  | Sum.inr _, Sum.inr _ => 0
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 1

end KPZErgodicity.AppendixD

end

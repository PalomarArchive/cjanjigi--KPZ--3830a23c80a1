module

public import KPZErgodicity.Frozen.AppendixD.DRadonCemetery
public import KPZErgodicity.Frozen.AppendixD.RadonQuotientTopology

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `dRadon`: the pullback of the cemetery metric along a homeomorphism onto a
closed subspace, as asserted in `lem:quotient`. No homeomorphism is chosen by default. -/
noncomputable def dRadon (φ : QuotientTestFamily) (Y : Set Radon)
    (f : @Homeomorph RadonQuotient Y radonQuotientTopology
      (TopologicalSpace.induced Subtype.val radonTopology)) (x y : RadonQuotient) : ℝ :=
  dRadonCemetery φ (f x).1 (f y).1

end KPZErgodicity.AppendixD

end

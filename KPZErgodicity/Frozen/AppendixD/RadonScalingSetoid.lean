module

public import KPZErgodicity.Frozen.AppendixD.RadonScaling

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The scaling equivalence relation on `radon` in `sec:quotient`. -/
def radonScalingSetoid : Setoid Radon where
  r := radonScaling
  iseqv := {
    refl := by
      intro x
      cases x with
      | inl μ => exact measureScalingSetoid.refl μ.1.1
      | inr _ => trivial
    symm := by
      intro x y h
      cases x <;> cases y
      · exact measureScalingSetoid.symm h
      · cases h
      · cases h
      · trivial
    trans := by
      intro x y z hxy hyz
      cases x <;> cases y <;> cases z
      · exact measureScalingSetoid.trans hxy hyz
      · cases hyz
      · cases hxy
      · cases hxy
      · cases hxy
      · cases hxy
      · cases hyz
      · trivial }

end KPZErgodicity.AppendixD

end

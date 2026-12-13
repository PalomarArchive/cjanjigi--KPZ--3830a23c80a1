module

public import PathLaws.Monotone.MeasurableJumpSet

@[expose] public section

open MeasureTheory

namespace PathLaws.Monotone

/-- Equality of the full jump sets is measurable, the law-transfer step of
H `thm:jumps_every_edge` with repair KH-E5. -/
theorem measurableSet_jumpSet_eq_provider :
    MeasurableSet {p : MonotoneCadlagPath × MonotoneCadlagPath |
      jumpSet p.1.1 = jumpSet p.2.1} :=
  MeasurableJumps.measurableSet_jumpSet_eq

end PathLaws.Monotone

end

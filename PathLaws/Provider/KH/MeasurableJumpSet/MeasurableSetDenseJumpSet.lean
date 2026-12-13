module

public import PathLaws.Monotone.MeasurableJumpSet

@[expose] public section

open MeasureTheory

namespace PathLaws.Monotone

/-- Density of the jump set is measurable, as required for the law transfer in
H `thm:jumps_every_edge` with repair KH-E5. -/
theorem measurableSet_dense_jumpSet_provider :
    MeasurableSet {F : MonotoneCadlagPath | Dense (jumpSet F.1)} :=
  MeasurableJumps.measurableSet_dense_jumpSet

end PathLaws.Monotone

end

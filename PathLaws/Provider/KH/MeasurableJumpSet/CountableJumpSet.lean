module

public import PathLaws.Monotone.MeasurableJumpSet

@[expose] public section

namespace PathLaws.Monotone

/-- Monotone càdlàg paths have countably many jumps, as required by
H `thm:jumps_every_edge` (KH-E5). -/
theorem countable_jumpSet_provider (F : MonotoneCadlagPath) :
    (jumpSet F.1).Countable :=
  MeasurableJumps.jumpSet_countable F

end PathLaws.Monotone

end

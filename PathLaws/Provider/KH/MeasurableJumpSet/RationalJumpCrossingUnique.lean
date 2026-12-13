module

public import PathLaws.Monotone.MeasurableJumpCode

@[expose] public section

namespace PathLaws.Monotone

/-- A rational level codes at most one jump of a monotone path, as used in
H `thm:jumps_every_edge` (KH-E5). -/
theorem rational_jump_crossing_unique_provider (F : MonotoneCadlagPath)
    (q : ℚ) (s t : ℝ) (hs : rational_jump_crossing F.1 q s)
    (ht : rational_jump_crossing F.1 q t) : s = t :=
  MeasurableJumps.crossing_unique F q s t hs ht

end PathLaws.Monotone

end

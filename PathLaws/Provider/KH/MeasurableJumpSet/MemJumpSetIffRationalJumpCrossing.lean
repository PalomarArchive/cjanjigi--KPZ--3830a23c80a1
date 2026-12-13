module

public import PathLaws.Monotone.MeasurableJumpCode

@[expose] public section

namespace PathLaws.Monotone

/-- A discontinuity crosses a rational level strictly, the measurable jump-set
step of H `thm:jumps_every_edge` (KH-E5). -/
theorem mem_jumpSet_iff_rational_jump_crossing_provider (F : MonotoneCadlagPath)
    (t : ℝ) :
    t ∈ jumpSet F.1 ↔ ∃ q : ℚ, rational_jump_crossing F.1 q t :=
  MeasurableJumps.mem_jumpSet_iff F t

end PathLaws.Monotone

end

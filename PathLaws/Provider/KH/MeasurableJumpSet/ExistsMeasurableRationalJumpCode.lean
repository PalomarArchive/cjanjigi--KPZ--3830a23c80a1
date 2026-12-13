module

public import PathLaws.Monotone.MeasurableJumpCode

@[expose] public section

open MeasureTheory

namespace PathLaws.Monotone

/-- The jump set has a measurable rational-level enumeration, the measurable-law
repair KH-E5 for H `thm:jumps_every_edge`. -/
theorem exists_measurable_rational_jump_code_provider :
    ∃ code : MonotoneCadlagPath → ℚ → ℝ ⊕ Unit,
      Measurable code ∧
      (∀ (F : MonotoneCadlagPath) (q : ℚ) (t : ℝ),
        code F q = Sum.inl t ↔ rational_jump_crossing F.1 q t) ∧
      ∀ (F : MonotoneCadlagPath) (t : ℝ),
        t ∈ jumpSet F.1 ↔ ∃ q : ℚ, code F q = Sum.inl t :=
  ⟨MeasurableJumps.rationalJumpCode, MeasurableJumps.measurable_rationalJumpCode,
    MeasurableJumps.rationalJumpCode_eq_iff, MeasurableJumps.mem_jumpSet_iff_code⟩

end PathLaws.Monotone

end

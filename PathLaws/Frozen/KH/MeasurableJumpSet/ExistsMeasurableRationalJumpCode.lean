-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.MeasurableJumpSet.MonotoneCadlagPath
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.Rat
public import PathLaws.Frozen.KH.MeasurableJumpSet.JumpSet
public import PathLaws.Frozen.KH.MeasurableJumpSet.RationalJumpCrossing
import PathLaws.Provider.KH.MeasurableJumpSet.ExistsMeasurableRationalJumpCode

@[expose] public section

open MeasureTheory

namespace PathLaws.Monotone

theorem exists_measurable_rational_jump_code :
    ∃ code : MonotoneCadlagPath → ℚ → ℝ ⊕ Unit,
      Measurable code ∧
      (∀ (F : MonotoneCadlagPath) (q : ℚ) (t : ℝ),
        code F q = Sum.inl t ↔ rational_jump_crossing F.1 q t) ∧
      ∀ (F : MonotoneCadlagPath) (t : ℝ),
        t ∈ jumpSet F.1 ↔ ∃ q : ℚ, code F q = Sum.inl t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Monotone.exists_measurable_rational_jump_code_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Monotone

end
-- FROZEN_ANCHOR_SUFFIX_END

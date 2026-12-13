-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.QueueScaling.TTransform
public import PathLaws.Frozen.KH.QueueScaling.TTransformPinned
public import PathLaws.Frozen.KH.QueueScaling.TTransformPaths
public import PathLaws.Queues.Scaling

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

theorem tTransform_measurable (γ : PositiveTemperature) (α : ℝ) (n : ℕ) :
    Measurable (tTransform γ α) ∧ Measurable (tTransformPinned γ α) ∧
      Measurable (tTransformPaths γ α (n := n)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.tTransform_measurable_provider γ α n
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END

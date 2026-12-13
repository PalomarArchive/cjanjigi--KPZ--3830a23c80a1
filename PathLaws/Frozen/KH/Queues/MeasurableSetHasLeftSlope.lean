-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.HasLeftSlope
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
import PathLaws.Queues.Basic

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

theorem measurableSet_has_left_slope :
    MeasurableSet {p : PinnedPath × ℝ | has_left_slope p.1 p.2} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.measurableSet_has_left_slope_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END

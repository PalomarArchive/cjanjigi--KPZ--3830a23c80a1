-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.SemiDiscrete.ExpProfile
public import KPZHorizon.Frozen.SemiDiscrete.IsNormalizedSdBoundary
public import KPZHorizon.Frozen.SemiDiscrete.SdQueueInputs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Queues.HasLeftSlope
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
import KPZHorizon.SemiDiscrete

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws PathLaws.Queues PathLaws.Polymer.SemiDiscrete
universe u

namespace KPZHorizon

theorem sd_boundary_queues_of_left_slopes (β : PositiveTemperature)
    (B : ℤ → PinnedPath) (n : ℕ) (Y : PinnedPath) (l : ℝ) (hl : 0 < l)
    (hB : ∀ j : Fin (n + 1), has_left_slope (B (j.1 : ℤ)) 0)
    (hY : has_left_slope Y l) :
    (∃! η : PinnedPath, is_d_iterate β (n + 1) (sdQueueInputs B n Y) η) ∧
      ∀ η : PinnedPath, is_d_iterate β (n + 1) (sdQueueInputs B n Y) η →
        has_left_slope η l ∧ is_normalized_sd_boundary β (fun j => (B j).1) (n : ℤ)
          (expProfile β Y.1) (expProfile β η.1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.sd_boundary_queues_of_left_slopes_provider β B n Y l hl hB hY
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END

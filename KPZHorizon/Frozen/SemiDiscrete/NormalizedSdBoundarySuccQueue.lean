-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.SemiDiscrete.ExpProfile
public import KPZHorizon.Frozen.SemiDiscrete.IsNormalizedSdBoundary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
import KPZHorizon.SemiDiscrete

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws PathLaws.Queues PathLaws.Polymer.SemiDiscrete
universe u

namespace KPZHorizon

theorem normalized_sd_boundary_succ_queue (β : PositiveTemperature)
    (B : ℤ → PinnedPath) (n : ℕ) (Y η ζ : PinnedPath)
    (hη : is_normalized_sd_boundary β (fun j => (B j).1) (n : ℤ)
      (expProfile β Y.1) (expProfile β η.1))
    (hζ : is_d β (B ((n : ℤ) + 1)) η ζ) :
    is_normalized_sd_boundary β (fun j => (B j).1) ((n : ℤ) + 1)
      (expProfile β Y.1) (expProfile β ζ.1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.normalized_sd_boundary_succ_queue_provider β B n Y η ζ hη hζ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END

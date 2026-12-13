-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.HorizonLeftProfile
public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.Horizon.IsRationalHorizonExtension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Cadlag.IncrementLe
public import PathLaws.Frozen.KH.Cadlag.MonotoneRationalProfiles
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
import KPZHorizon.Horizon

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

theorem rational_horizon_bracketing
    (f : PathLaws.Cadlag.MonotoneRationalProfiles) (F : HorizonPath)
    (hF : is_rational_horizon_extension f F) :
    (∀ (l : ℝ) (a b : ℚ), (a : ℝ) < l → l < (b : ℝ) →
      PathLaws.Cadlag.increment_le (f.1 a) (F.1 l) ∧
        PathLaws.Cadlag.increment_le (F.1 l) (f.1 b)) ∧
      ∀ l : ℝ,
        Tendsto F.1 (𝓝[>] l) (𝓝 (F.1 l)) ∧
        Tendsto F.1 (𝓝[<] l) (𝓝 (horizonLeftProfile F l)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.rational_horizon_bracketing_provider f F hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END

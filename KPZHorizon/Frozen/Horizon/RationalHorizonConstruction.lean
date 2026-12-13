-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.HorizonLeftProfile
public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.Frozen.Horizon.IsRationalHorizonExtension
public import KPZHorizon.Frozen.Horizon.IsRationalHorizonLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Cadlag.MonotoneIncrements
public import PathLaws.Frozen.KH.Cadlag.MonotoneRationalProfiles
public import PathLaws.Frozen.KH.Cadlag.PinnedProfiles
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.Q
import KPZHorizon.HorizonExistence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

theorem rational_horizon_construction (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    ∃ (ext : PathLaws.Cadlag.MonotoneRationalProfiles → HorizonPath)
      (QS : ProbabilityMeasure PathLaws.Cadlag.MonotoneRationalProfiles),
      Measurable ext ∧
      (∀ f, is_rational_horizon_extension f (ext f) ∧
        PathLaws.Cadlag.pinned_profiles (ext f).1 ∧
        PathLaws.Cadlag.monotone_increments (ext f).1) ∧
      (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val = Q ∧
      (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map ext = μ ∧
      (∀ᵐ f ∂(QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles),
        ∀ q : ℚ, (ext f).1 (q : ℝ) = f.1 q ∧
          horizonLeftProfile (ext f) (q : ℝ) = f.1 q) ∧
      ∀ l : ℝ,
        PathLaws.is_two_sided_brownian_with_drift
          (fun f => (ext f).1 l) QS 1 l ∧
        PathLaws.is_two_sided_brownian_with_drift
          (fun f => horizonLeftProfile (ext f) l) QS 1 l :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.rational_horizon_construction_provider β Q hQ μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END

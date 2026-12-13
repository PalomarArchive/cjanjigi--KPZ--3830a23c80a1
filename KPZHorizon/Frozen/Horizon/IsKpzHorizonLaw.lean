module

public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.Horizon.HorizonPath
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Cadlag.ProfileProjection
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.WholeLineProducts.BundleProfiles

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

def is_kpz_horizon_law (β : PositiveTemperature)
    (P : Measure HorizonPath) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ (n : ℕ) (lam : OrderedDrifts n), ∃ μ : Measure (Fin n → PinnedPath),
      is_mu β lam μ ∧
        P.map (PathLaws.Cadlag.profileProjection lam.1) =
          μ.map (fun Y => PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1))

end KPZHorizon

end

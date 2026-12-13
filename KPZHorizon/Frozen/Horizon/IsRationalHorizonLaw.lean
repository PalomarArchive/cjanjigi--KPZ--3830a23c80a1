module

public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import KPZHorizon.Frozen.Horizon.RationalDrifts
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.WholeLineProducts.BundleProfiles

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

def is_rational_horizon_law (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℚ) (ha : StrictMono a),
    ∃ μ : Measure (Fin n → PinnedPath), is_mu β (rationalDrifts a ha) μ ∧
      (Q : Measure (ℚ → C(ℝ, ℝ))).map
        (fun f => PathLaws.WholeLine.bundleProfiles (fun i => f (a i))) =
          μ.map (fun Y => PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1))

end KPZHorizon

end

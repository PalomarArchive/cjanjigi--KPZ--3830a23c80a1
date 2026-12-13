module

public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

def rationalDrifts {n : ℕ} (a : Fin n → ℚ) (ha : StrictMono a) : OrderedDrifts n :=
  ⟨fun i => (a i : ℝ), fun _ _ hij => Rat.cast_lt.mpr (ha hij)⟩

end KPZHorizon

end

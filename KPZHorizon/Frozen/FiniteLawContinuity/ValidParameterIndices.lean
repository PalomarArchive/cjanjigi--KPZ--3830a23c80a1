module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

abbrev ValidParameterIndices {k : ℕ} (βN : ℕ → ℝ) (lamN : ℕ → Fin k → ℝ) :=
  {N : ℕ // 0 < βN N ∧ StrictMono (lamN N)}

end KPZHorizon

end

module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerFamily
public import KPZErgodicity.Frozen.Main.StationaryPolymerDeviations.GenericVelocityInterval

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable def genericVelocityIntervalMass (Q : GenericPolymerFamily)
    (t : AppendixC.PositiveReal) (mu nu : ℝ) : ℝ≥0∞ :=
  (Q t.1 0).toMeasure (genericVelocityInterval t mu nu)

end KPZErgodicity

end

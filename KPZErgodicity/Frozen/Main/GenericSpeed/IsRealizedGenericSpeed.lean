module

public import KPZErgodicity.Frozen.AppendixC.Extension.US
public import KPZErgodicity.Frozen.AppendixC.Extension.RS
public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import KPZErgodicity.Frozen.Main.PolymerLimits.BackwardPolymerTime
public import KPZErgodicity.Frozen.Main.PolymerLimits.BackwardPolymerTimeFilter

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

def is_realized_generic_speed (X : C(ℝ, ℝ)) (v : EReal) : Prop :=
  Tendsto (fun r : BackwardPolymerTime 0 => ((X r.1 / r.1 : ℝ) : EReal))
    (backwardPolymerTimeFilter 0) (𝓝 v)

end KPZErgodicity

end

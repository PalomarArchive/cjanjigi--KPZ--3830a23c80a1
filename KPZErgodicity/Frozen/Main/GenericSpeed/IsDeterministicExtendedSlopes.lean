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
public import KPZErgodicity.Frozen.AppendixC.Extension.State
public import KPZErgodicity.Frozen.Main.GenericSpeed.HasStationaryRightSlope
public import KPZErgodicity.Frozen.Main.GenericSpeed.HasStationaryLeftSlope

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

def is_deterministic_extended_slopes (P : Measure AppendixCExtension.State)
    (lamMinus lamPlus : EReal) : Prop :=
  P {f | has_stationary_right_slope f lamPlus} = 1 ∧
  P {f | has_stationary_left_slope f lamMinus} = 1

end KPZErgodicity

end

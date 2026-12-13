module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def green_positive (z : GreensCDRP.NormalizedGreenFunction) : Prop :=
  ∀ p : ↥GreensCDRP.timeOrderedQuadruples, 0 < z (p, 1)

end KPZErgodicity

end

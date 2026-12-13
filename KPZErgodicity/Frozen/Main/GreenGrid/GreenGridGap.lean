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

def green_grid_gap (δ s t : ℝ) : Prop :=
  0 < δ ∧ δ ≤ t - s

end KPZErgodicity

end

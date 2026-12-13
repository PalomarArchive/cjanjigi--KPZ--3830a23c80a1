module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.DiscreteSubset
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridGap

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def greenTerminalGridBox (S T V : ℕ+ → Set ℝ) (C M δ : ℝ) (n : ℕ+) :
    Set ↥GreensCDRP.strictTimeOrderedQuadruples :=
  {p | p.1.1 ∈ S n ∧ p.1.2.2.1 ∈ T n ∧ p.1.2.2.2 ∈ V n ∧
    (p.1.1, p.1.2.2.1, p.1.2.2.2) ∈
      GreensCDRP.timeSpaceTripleGapBox (C * (n : ℝ)) (C * (n : ℝ)) δ ∧
    green_grid_gap δ p.1.1 p.1.2.2.1 ∧ |p.1.2.1| ≤ M * (n : ℝ)}

end KPZErgodicity

end

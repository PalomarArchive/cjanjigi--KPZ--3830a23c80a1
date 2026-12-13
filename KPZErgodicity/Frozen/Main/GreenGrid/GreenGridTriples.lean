module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.DiscreteSubset
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridGap
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenRoundedRadius

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def greenGridTriples (S T V : ℕ+ → Set ℝ) (C δ : ℝ) (n : ℕ+) :
    Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ S n ∧ p.2.1 ∈ T n ∧ p.2.2 ∈ V n ∧
    p ∈ GreensCDRP.timeSpaceTripleGapBox
      (greenRoundedRadius C n) (greenRoundedRadius C n) δ ∧
    green_grid_gap δ p.1 p.2.1}

end KPZErgodicity

end

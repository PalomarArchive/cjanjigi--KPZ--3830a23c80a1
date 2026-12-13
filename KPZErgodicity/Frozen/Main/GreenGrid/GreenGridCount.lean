module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.DiscreteSubset
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridTriples

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def greenGridCount (S T V : ℕ+ → Set ℝ) (C δ : ℝ) (n : ℕ+) : ℕ∞ :=
  (greenGridTriples S T V C δ n).encard

end KPZErgodicity

end

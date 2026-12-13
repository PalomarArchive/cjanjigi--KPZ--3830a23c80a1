module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.DiscreteSubset
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridCount

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def green_grid_polynomial_count (S T V : ℕ+ → Set ℝ) (C δ : ℝ) : Prop :=
  ∃ K d : ℕ, 0 < K ∧ ∀ n : ℕ+,
    greenGridCount S T V C δ n ≤ (K * (n : ℕ) ^ d : ℕ)

end KPZErgodicity

end

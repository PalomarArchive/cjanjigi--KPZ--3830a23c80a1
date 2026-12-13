module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.DiscreteSubset
public import KPZErgodicity.Frozen.Main.GreenGrid.PositiveGreenFunction
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenTerminalGridBox
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridLogError

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def greenTerminalGridError (z : PositiveGreenFunction)
    (S T V : ℕ+ → Set ℝ) (C M δ : ℝ) (n : ℕ+) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ)⁻¹) *
    ⨆ p : ↥(greenTerminalGridBox S T V C M δ n),
      ENNReal.ofReal |greenGridLogError z p.1|

end KPZErgodicity

end

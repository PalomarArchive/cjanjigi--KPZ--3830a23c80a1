module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import KPZErgodicity.Frozen.Main.GreenGrid.PositiveGreenFunction
public import KPZErgodicity.Frozen.Main.GreenShape.GreenExpandingBox
public import KPZErgodicity.Frozen.Main.GreenShape.GreenShapeLogError

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def greenExpandingBoxError (z : PositiveGreenFunction)
    (C : ℝ) (n : ℕ+) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ)⁻¹) *
    ⨆ p : ↥(greenExpandingBox C n), ENNReal.ofReal |greenShapeLogError z p.1|

end KPZErgodicity

end

module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import KPZErgodicity.Frozen.Main.GreenGrid.PositiveGreenFunction

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def greenShapeLogError (z : PositiveGreenFunction)
    (p : ↥GreensCDRP.timeOrderedQuadruples) : ℝ :=
  Real.log (GreensCDRP.normalizedGreen z.1 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) +
    (p.1.2.2.1 - p.1.1) / 24

end KPZErgodicity

end

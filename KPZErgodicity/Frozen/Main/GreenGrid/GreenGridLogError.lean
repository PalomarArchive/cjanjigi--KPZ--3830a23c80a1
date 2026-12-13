module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.DiscreteSubset
public import KPZErgodicity.Frozen.Main.GreenGrid.PositiveGreenFunction

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def greenGridLogError (z : PositiveGreenFunction)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) : ℝ :=
  Real.log (GreensCDRP.greenFunction z.1 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) +
    (p.1.2.2.1 - p.1.1) / 24 +
    (p.1.2.2.2 - p.1.2.1) ^ 2 / (2 * (p.1.2.2.1 - p.1.1))

end KPZErgodicity

end

module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def greenExpandingBox (C : ℝ) (n : ℕ+) : Set ↥GreensCDRP.timeOrderedQuadruples :=
  {p | p.1 ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ))}

end KPZErgodicity

end

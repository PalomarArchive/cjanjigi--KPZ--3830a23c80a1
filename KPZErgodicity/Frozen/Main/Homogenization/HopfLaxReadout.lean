module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.Homogenization.HomogenizationPotential

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def hopfLaxReadout (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (x : ℝ) : ℝ :=
  t.1 / 24 + ⨅ z : ℝ, (x - z) ^ 2 / (2 * t.1) + U.1 z

end KPZErgodicity

end

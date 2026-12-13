module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.Homogenization.HomogenizationPotential
public import KPZErgodicity.Frozen.Main.Homogenization.HopfLaxReadout

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def homogenizationCompactError (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (H : Set.Ioi (0 : ℝ) → ℝ → ℝ)
    (K : Set ℝ) (ε : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ⨆ x : K, ENNReal.ofReal |ε.1 * H ε (ε.1⁻¹ * x.1) + hopfLaxReadout U t x.1|

end KPZErgodicity

end

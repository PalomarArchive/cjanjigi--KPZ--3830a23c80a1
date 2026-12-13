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

noncomputable def scaledPotential (U : HomogenizationPotential)
    (ε : Set.Ioi (0 : ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => ε.1⁻¹ * U.1 (ε.1 * x), by fun_prop⟩

end KPZErgodicity

end

module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.HeightEvolution.BorelHeight
public import KPZErgodicity.Frozen.Main.Homogenization.HomogenizationPotential
public import KPZErgodicity.Frozen.Main.Homogenization.ScaledPotential

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def homogenizationInitialHeight (U : HomogenizationPotential)
    (ε : Set.Ioi (0 : ℝ)) : BorelHeight :=
  ⟨fun x => -scaledPotential U ε x, (scaledPotential U ε).continuous.neg.measurable⟩

end KPZErgodicity

end

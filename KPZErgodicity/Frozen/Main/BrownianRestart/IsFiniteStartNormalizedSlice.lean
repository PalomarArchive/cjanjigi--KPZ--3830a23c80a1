module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.ICM
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import KPZInvariance.Frozen.BI.K18MainTheorem.IsNormalizedSliceSuperpositionProfile
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Defs
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartValue

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

def is_finite_start_normalized_slice (S T : ℝ) (hst : S ≤ T)
    (u : BrownianStartSolution) (v : KPZInvariance.CicmSlice) : Prop :=
  ∀ x : ℝ, v.1.1 x =
    brownianStartValue S u T hst x / brownianStartValue S u T hst 0

end KPZErgodicity

end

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
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartFutureRestriction
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawSpace

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

def finiteStartLawRestriction {Ω : Type*} (D : Set ℝ) (T R : ℝ) (htr : T ≤ R)
    (p : FiniteStartLawSpace Ω D T) : FiniteStartLawSpace Ω D R :=
  (p.1, fun lam => finiteStartFutureRestriction T R htr (p.2 lam))

end KPZErgodicity

end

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
public import KPZErgodicity.Frozen.Main.BrownianStart.FiniteStartIncrementPath

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

def finiteStartFutureRestriction (T R : ℝ) (htr : T ≤ R)
    (b : FiniteStartIncrementPath T) : FiniteStartIncrementPath R :=
  ⟨fun p => b ((⟨p.1.1.1, htr.trans p.1.1.2⟩, p.1.2),
      (⟨p.2.1.1, htr.trans p.2.1.2⟩, p.2.2)),
    b.continuous.comp (by fun_prop)⟩

end KPZErgodicity

end

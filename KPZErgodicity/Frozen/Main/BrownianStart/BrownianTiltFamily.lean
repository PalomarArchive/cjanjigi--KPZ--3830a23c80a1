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

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

noncomputable def brownianTiltFamily (B : C(ℝ, ℝ)) (lam : ℝ) :
    KPZInvariance.PositiveProfile :=
  ⟨KPZInvariance.initialProfile B lam, fun x => Real.exp_pos (B x + lam * x)⟩

end KPZErgodicity

end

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
public import KPZErgodicity.Frozen.Main.BrownianStart.FiniteStartIncrements
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSample
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartFamily
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawSpace

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

noncomputable def finiteStartLawReadout
    {Ω : Type*} (D : Set ℝ) (T : ℝ) (U : BrownianStartFamily Ω) (S : Set.Iic T) :
    BrownianStartSample Ω → FiniteStartLawSpace Ω D T :=
  fun p => (p.1, fun lam : D => finiteStartIncrements S T S.2 (U (S, lam) p))

end KPZErgodicity

end

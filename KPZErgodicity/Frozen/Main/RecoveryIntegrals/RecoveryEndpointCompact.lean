module

public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryEndpoint

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

def recoveryEndpointCompact (C tau : ℝ) : Set RecoveryEndpoint :=
  {q | |q.1.1| ≤ C ∧ |q.1.2.1| ≤ C ∧ |q.1.2.2.1| ≤ C ∧
    |q.1.2.2.2| ≤ C ∧ tau ≤ q.1.2.2.1 - q.1.1}

end KPZErgodicity

end

module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def busemannAnchoredSpatialGrowthError (b : ContinuousCocycle)
    (lam t : ℝ) (x : {x : ℝ // x ≠ 0}) : ℝ≥0∞ :=
  ENNReal.ofReal (|x.1|⁻¹ * |b ((0,0),(t,x.1)) - lam * x.1|)

end KPZErgodicity

end

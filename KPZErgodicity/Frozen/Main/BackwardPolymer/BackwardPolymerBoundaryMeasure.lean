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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Constructions.Pi
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def backwardPolymerBoundaryMeasure (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (r : ℝ) : Measure ℝ :=
  volume.withDensity (fun w => ENNReal.ofReal (Real.exp (b lam sig ((r,0),(r,w)))))

end KPZErgodicity

end

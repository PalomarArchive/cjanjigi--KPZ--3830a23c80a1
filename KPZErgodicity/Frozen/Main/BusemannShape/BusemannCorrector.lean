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
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.SignedCocycle.UnsignedBusemann
public import KPZErgodicity.Frozen.Main.CocycleDrift.CocycleTimeSlope

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable def busemannCorrector (b : SignedCocycle) (p : ℝ)
    (heq : -p ∈ equalSignDomain b) : C(ℝ × ℝ, ℝ) :=
  ⟨fun q => -unsignedBusemann b ⟨-p, heq⟩ ((0,0),q) - p * q.2 +
    cocycleTimeSlope p * q.1, by fun_prop⟩

end KPZErgodicity

end

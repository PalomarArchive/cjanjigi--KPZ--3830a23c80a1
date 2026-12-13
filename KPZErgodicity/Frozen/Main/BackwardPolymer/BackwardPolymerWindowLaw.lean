module

public import GreensCDRP.Polymer.PathLaw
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
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerWindow

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def backwardPolymerWindowLaw (s t : ℝ) (Q : BackwardPolymerLaw t) :
    GreensCDRP.PathLaw s t :=
  Q.map (backwardPolymerWindow s t)

end KPZErgodicity

end
